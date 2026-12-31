module

public import Unconditional.BrauerCupZero
public import Unconditional.EulerTate
public import GlobalProof.LimHypotheses

@[expose] public section


/-! Local Tate duality in bidegree (2,0) with the unramified normalization. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Euler ValuativeRel GroundTheory.ProfCoh CategoryTheory NewProof.Selmer NewProof.Selmer.Standard
attribute [local instance 2000] Rep.hV2
set_option maxRecDepth 13000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option Elab.async false
attribute [local instance 2500] Submodule.module

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem tateTransferZero {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (A B : Rep.{0} (ULift.{0} ℤ) Gal(E/F)) [IsDiscreteRep A] [IsDiscreteRep B] [Finite A]
    (hc : (Nat.card A : F) ≠ 0) (u : X ≃+ cohomology A 2) (v : Y ≃+ cohomology B 0)
    (φ : B ≅ cartierDual F E A) :
    ∃ f : X →+ Y →+ RationalCircle, Function.Injective f.flip ∧
      ∀ x y, f x y = QZ.toAddCircle (localDualityPairing F E A (r:=2) (s:=0) rfl
        (u x) ((cohomologyMap φ.hom 0).hom (v y))) :=
  Euler.transfer _ (bijective_localDualityPairing_flip A hc (show 2 + 0 = 2 from rfl)).1 u
    (v.trans (cohomologyAddEquivOfIso φ 0))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

theorem localTateZero (v : FinPrime K) (T B : NewProof.Selmer.Action ℤ (localGroup v)) (j : ℕ)
    (e : FiniteDual T B ((ε).comp ((Y).loc v)) j) (hp : residueChar v ≠ p)
    (hu : IsUnit (Nat.card T.M : v.val))
    (hi : Lim.IsCartier r e (MonoidHom.id (localGroup v)) ((Y).loc v)) :
    ∃ t : T.H2 →+ B.H0 →+ RationalCircle, Function.Injective t.flip ∧
      ∀ (x : T.Z2) (y : B.H0),
        t (T.d1.range.mkQ x) y = Normalize.trace L r (Brauer.invariants L) (base v) 1 (fun g h => e.e.pair (x.val g h) y.val) := by
  let M := L (base v)
  let C := M.comparison
  let A := rep T C.e C.he
  let D' := rep B C.e C.he
  let : Finite (rep T C.e C.he) := e.finiteT
  have hc : (Nat.card A : M.F) ≠ 0 := natCast_ne_zero_of_residueField (residue_ne M hu)
  obtain ⟨φ,ev⟩ := localIso C r e hp hi
  obtain ⟨t,inj,ht⟩ := tateTransferZero A D' hc
    (two T C.e C.he C.continuous_symm) (zero B C.e C.he) φ
  refine ⟨t,inj,?_⟩
  intro x y
  exact (ht (T.d1.range.mkQ x) y).trans (Brauer.local_cup_zero C r e φ.hom ev x y)

#print axioms localTateZero
end GlobalProof.FF.Brauer
end
