module

public import NewProof.SelmerRootEncode

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local Brauer group on ordinary continuous cochains

The invariant is an additive character on H² with coefficients in
the multiplicative group of the local algebraic closure. The quotient
uses all continuous cocycles and arbitrary continuous coboundaries.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField NewProof.Local Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 65000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S₀ S : Finset (Place K)}
  (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)

open GroundTheory.ProfCoh


abbrev TwoUnits (v : Place K) := GroupAt v → GroupAt v → (ClosureAt v)ˣ

def brauerCycles (v : Place K) : Subgroup (TwoUnits v) where
  carrier := {z | IsLocallyConstant (Function.uncurry z) ∧
    ∀ g h k, z g h * z (g*h) k = autUnit v g (z h k) * z g (h*k)}
  one_mem' := ⟨IsLocallyConstant.const 1, fun _ _ _ => by simp⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨hx.1.mul hy.1,?_⟩
    intro g h k
    simp only [Pi.mul_apply,map_mul]
    rw [mul_mul_mul_comm,hx.2,hy.2,mul_mul_mul_comm]
  inv_mem' := by
    intro x hx
    refine ⟨hx.1.inv,?_⟩
    intro g h k
    simp only [Pi.inv_apply,map_inv,← mul_inv,hx.2]

def brauerBoundaries (v : Place K) : Subgroup (brauerCycles v) where
  carrier := {z | ∃ f : GroupAt v → (ClosureAt v)ˣ, IsLocallyConstant f ∧
    ∀ g h, z.val g h = autUnit v g (f h) / f (g*h) * f g}
  one_mem' := ⟨1,IsLocallyConstant.const 1,fun _ _ => by simp⟩
  mul_mem' := by
    rintro x y ⟨f,hf,hx⟩ ⟨b,hb,hy⟩
    refine ⟨f*b,hf.mul hb,fun g h => ?_⟩
    simp only [Subgroup.coe_mul,Pi.mul_apply,hx,hy,map_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ac_rfl
  inv_mem' := by
    rintro x ⟨f,hf,hx⟩
    refine ⟨f⁻¹,hf.inv,fun g h => ?_⟩
    simp only [Subgroup.coe_inv,Pi.inv_apply,hx,map_inv]
    simp only [div_eq_mul_inv,mul_inv]

abbrev BrauerAt (v : Place K) := Additive (brauerCycles v ⧸ brauerBoundaries v)

abbrev BrauerInvariant (K : Type) [Field K] [NumberField K] :=
  ∀ v : Place K, BrauerAt v →+ RationalCircle

def brauerRead (v : Place K) (z : TwoUnits v) : BrauerAt v := by
  classical
  exact if h : z ∈ brauerCycles v then
    Additive.ofMul (QuotientGroup.mk' (brauerBoundaries v) ⟨z,h⟩) else 0

lemma brauerRead_cycle (v : Place K) (z : TwoUnits v) (h : z ∈ brauerCycles v) :
    brauerRead v z = Additive.ofMul (QuotientGroup.mk' (brauerBoundaries v) ⟨z,h⟩) := by
  rw [brauerRead,dif_pos h]

lemma brauerRead_boundary (v : Place K) (f : GroupAt v → (ClosureAt v)ˣ)
    (hf : IsLocallyConstant f) :
    brauerRead v (fun g h => autUnit v g (f h) / f (g*h) * f g) = 0 := by
  rw [brauerRead]
  split
  · apply Additive.toMul.injective
    exact (QuotientGroup.eq_one_iff _).mpr ⟨f,hf,fun _ _ => rfl⟩
  · rfl

#print axioms BrauerAt
#print axioms brauerRead_boundary
end NewProof.Selmer.Number
