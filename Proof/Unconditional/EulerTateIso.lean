module

public import Unconditional.EulerCartier
public import Unconditional.EulerAction
public import GlobalProof.LimHypotheses

@[expose] public section


/-!
# Evaluation on the local Cartier dual

The isomorphism carries the given evaluation to the actual unit used
in the compact-support trace. We need no choices of generators for
local roots of unity.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open ValuativeRel GroundTheory.ProfCoh CategoryTheory NewProof.Selmer
attribute [local instance 2000] Rep.hV2
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type} [Field K] {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)
    {p j : ℕ} [Fact p.Prime] (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {T B : NewProof.Selmer.Action ℤ (D a)} {χ : D a →* ℤ_[p]ˣ} (e : FiniteDual T B χ j)
local notation "At" => rep T C.e C.he
local notation "Bt" => rep B C.e C.he

theorem localIso (hp : residueChar a.v ≠ p)
    (hi : Lim.IsCartier r e (MonoidHom.id (D a)) (D a).subtype) :
    ∃ φ : Bt ≅ cartierDual F E At, ∀ (x : T.M) (y : B.M),
      (φ.hom.hom y : At →ₗ[ULift.{0} ℤ] galUnits.{0} F E) x =
        Additive.ofMul (Normalize.read C r 1 (e.e.pair x y)) := by
  obtain ⟨i,hv,ha⟩ := hi
  have act (g : Gal(E/F)) (x : At) (y : Bt) :
      i ((Bt).ρ g y) x = rootMap (p^j) (C.e g).val (i y ((At).ρ g⁻¹ x)) := by
    rw [rep_apply,rep_apply,map_inv]
    exact ha (C.e g) x y
  have hm := residue_pow C j hp
  refine ⟨cartierIso C hm At Bt i act e.torsionT,?_⟩
  intro x y
  rw [cartierIso_apply]
  apply Additive.toMul.injective
  symm
  apply Normalize.read_eq
  rw [← roots_spec C hm, hv, inv_one]
  rfl

#print axioms localIso
end GlobalProof.FF.Euler
end
