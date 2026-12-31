module

public import Unconditional.BrauerTranslated
public import GlobalProof.FiniteDualityLocal

@[expose] public section


/-! Perfect local Tate pairing in bidegree (2,0), and the pairing
in bidegree (1,1), with the prescribed point and conjugating element. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Euler ValuativeRel GroundTheory.ProfCoh CategoryTheory NewProof.Selmer NewProof.Selmer.Standard
attribute [local instance 2000] Rep.hV2
attribute [local instance 2500] Submodule.module
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 135000

theorem transfer_perfect {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (A B : Rep.{0} (ULift.{0} ℤ) Gal(E/F)) [IsDiscreteRep A] [IsDiscreteRep B] [Finite A]
    (hc : (Nat.card A : F) ≠ 0) (u : X ≃+ cohomology A 2) (v : Y ≃+ cohomology B 0)
    (φ : B ≅ cartierDual F E A) :
    ∃ f : X →+ Y →+ RationalCircle, Function.Bijective f ∧ Function.Bijective f.flip ∧
      ∀ x y, f x y = QZ.toAddCircle (localDualityPairing F E A (r:=2) (s:=0) rfl
        (u x) ((cohomologyMap φ.hom 0).hom (v y))) := by
  obtain ⟨f,_,he⟩ := tateTransferZero A B hc u v φ
  let w := v.trans (cohomologyAddEquivOfIso φ 0)
  refine ⟨f,?_,?_,he⟩
  · exact bijective_transfer _ (bijective_localDualityPairing A hc (show 2 + 0 = 2 from rfl))
      u w f he
  · exact bijective_transfer _ (bijective_localDualityPairing_flip A hc (show 2 + 0 = 2 from rfl))
      w u f.flip (fun y x => he x y)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

theorem residue_point {a : Point K} (M : LocalModel a) {n : ℕ} (hu : IsUnit (n : a.v.val)) :
    (n : 𝓀[M.F]) ≠ 0 := by
  simpa only [map_natCast] using
    (hu.map (M.comparison.residue.toRingHom.comp (IsLocalRing.residue a.v.val))).ne_zero

include c

theorem local_perfect (a : Point K) (f : Γ) (T B : NewProof.Selmer.Action ℤ (D a)) (j : ℕ)
    (e : FiniteDual T B ((ε).comp (D a).subtype) j) :
    ∃ t : T.H2 →+ B.H0 →+ RationalCircle, Function.Bijective t ∧ Function.Bijective t.flip ∧
      ∀ (x : T.Z2) (y : B.H0),
        t (T.d1.range.mkQ x) y =
          Normalize.trace L r (invariants L) a f (fun g h => e.e.pair (x.val g h) y.val) := by
  let M := L a
  let C := M.comparison
  let A := rep T C.e C.he
  let D' := rep B C.e C.he
  let r' := translatedRoots r f
  let : Finite (rep T C.e C.he) := e.finiteT
  have hu := Lim.order_local c a.v j e.finiteT e.torsionT
  have hc : (Nat.card A : M.F) ≠ 0 := natCast_ne_zero_of_residueField (residue_point M hu)
  obtain ⟨φ,ev⟩ := localIso C r' e (away c a.v)
    (Lim.isCartier r' e (MonoidHom.id (D a)) (D a).subtype c (MonoidHom.ext fun _ => rfl))
  obtain ⟨t,h₁,h₂,ht⟩ := transfer_perfect A D' hc
    (two T C.e C.he C.continuous_symm) (zero B C.e C.he) φ
  refine ⟨t,h₁,h₂,?_⟩
  intro x y
  rw [← translated_trace]
  exact (ht (T.d1.range.mkQ x) y).trans (local_cup_zero C r' e φ.hom ev x y)

theorem local_tate (a : Point K) (f : Γ) :
    LocalTate (D a) ℤ ((ε).comp (D a).subtype) (Normalize.trace L r (invariants L) a f) := by
  have tr : Normalize.trace L r (invariants L) a f =
      Normalize.trace L (translatedRoots r f) (invariants L) a 1 :=
    funext fun _ => (translated_trace L r a f _).symm
  rw [tr]
  let M := L a
  let C := M.comparison
  let r' := translatedRoots r f
  refine ⟨Normalize.kills C c r' (invariants L a),?_⟩
  intro T B j e
  let A := rep T C.e C.he
  let D' := rep B C.e C.he
  let : Finite (rep T C.e C.he) := e.finiteT
  have hu := Lim.order_local c a.v j e.finiteT e.torsionT
  have hc : (Nat.card A : M.F) ≠ 0 := natCast_ne_zero_of_residueField (residue_point M hu)
  obtain ⟨φ,ev⟩ := localIso C r' e (away c a.v)
    (Lim.isCartier r' e (MonoidHom.id (D a)) (D a).subtype c (MonoidHom.ext fun _ => rfl))
  obtain ⟨t,hi,ht⟩ := tateTransfer A D' hc
    (Euler.one T C.e C.he C.continuous_symm) (Euler.one B C.e C.he C.continuous_symm) φ
  refine ⟨t,hi,?_⟩
  intro x y
  exact (ht (T.cl x) (B.cl y)).trans (local_cup C r' e φ.hom ev x y)

#print axioms local_perfect
#print axioms local_tate
end GlobalProof.FF.Brauer
end
