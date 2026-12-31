module

public import Unconditional.BrauerPairZero
public import NewProof.SelmerScalarTate

@[expose] public section


/-! Restricting the right argument to global invariants maintains
right nondegeneracy at each local prime. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer NewProof.Selmer.Standard
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 68000
attribute [local instance 2500] Submodule.module

variable {Q H : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ}
    {T B : NewProof.Selmer.Action ℤ Q}

def invRes (l : H →* Q) (hl : Continuous l) (B : NewProof.Selmer.Action ℤ Q) :
    B.H0 →+ (B.restrict l hl).H0 :=
  AddMonoidHom.mk' (fun y =>
    ⟨y.val, ((B.restrict l hl).invariant_iff _).mpr fun g =>
      (B.invariant_iff y.val).mp y.property (l g)⟩) (fun _ _ => rfl)

omit [IsTopologicalGroup Q] [IsTopologicalGroup H] in
theorem invRes_inj (l : H →* Q) (hl : Continuous l) (B : NewProof.Selmer.Action ℤ Q) :
    Function.Injective (invRes l hl B) := by
  intro y z h
  have e := congrArg Subtype.val h
  exact Subtype.ext e

def localTwo (l : H →* Q) (hl : Continuous l) (T : NewProof.Selmer.Action ℤ Q) (x : T.Z2) :
    (T.restrict l hl).Z2 :=
  ⟨fun g h => x.val (l g) (l h),x.property.1.comp_continuous (hl.prodMap hl),by
    intro g h k
    simp only [map_mul]
    exact x.property.2 _ _ _⟩

variable {K : Type} [Field K] (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (c : Cross K p)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include c in
theorem local_at (v : FinPrime K) (l : localGroup v →* Q) (hl : Continuous l)
    (hχ : χ.comp l = (ε).comp ((Y).loc v)) (e : FiniteDual T B χ j) :
    ∃ f : (T.restrict l hl).H2 →+ B.H0 →+ RationalCircle, Function.Injective f.flip ∧
      ∀ (x : T.Z2) (y : B.H0),
        f (T.res2 l hl (T.d1.range.mkQ x)) y =
          Normalize.trace L r (invariants L) (base v) 1
            (fun g h => e.e.pair (x.val (l g) (l h)) y.val) := by
  let d := localDual e l hl _ hχ
  obtain ⟨t,inj,ht⟩ := localTateZero L r v _ _ j d (away c v)
    (Lim.order_local c v j d.finiteT d.torsionT)
    (Lim.isCartier r d (MonoidHom.id (localGroup v)) ((Y).loc v) c (MonoidHom.ext fun _ => rfl))
  exact ⟨(t.flip.comp (invRes l hl B)).flip,inj.comp (invRes_inj l hl B),fun x y =>
    ht (localTwo l hl T x) (invRes l hl B y)⟩


#print axioms local_at
end GlobalProof.FF.Brauer
end
