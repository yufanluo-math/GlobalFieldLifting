module

public import NewProof.FramedField
public import WittFractionPadicBase
public import ActualFinitePadicFieldHasAWittSubringWithItsOwnResidue433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A large coefficient order

Use the compositum with the normal closure of the local base field.
An embedding of the fraction field of the prescribed Witt ring induces
an embedding of the prescribed finite residue field into the actual
residue field of the integral closure.
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing LiftingAudit LiftingAudit.WittFractionPadicBase
open scoped Padic

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L] [CharP L p]

local notation "W" => WittVector p L
local notation "V" => FractionRing W
local notation "W₀" => WittVector p (ZMod p)

def zToWitt : ℤ_[p] →+* W :=
  (WittVector.map (residuePrimeMap p L)).comp (WittVector.equiv p).symm.toRingHom

theorem finite_over_integers :
    letI : Algebra ℤ_[p] W := (zToWitt p L).toAlgebra
    Module.Finite ℤ_[p] W := by
  let : Algebra ℤ_[p] W₀ := (WittVector.equiv p).symm.toRingHom.toAlgebra
  let : Algebra W₀ W := (WittVector.map (residuePrimeMap p L)).toAlgebra
  let : Algebra ℤ_[p] W := (zToWitt p L).toAlgebra
  let : IsScalarTower ℤ_[p] W₀ W := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite ℤ_[p] W₀ := Module.Finite.of_surjective
    (Algebra.ofId ℤ_[p] W₀).toLinearMap (WittVector.equiv p).symm.surjective
  let : Module.Finite W₀ W := finiteWittResidueExtension p (residuePrimeMap p L)
  exact Module.Finite.trans W₀ W

section
variable (E : Type) [Field E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
local notation "S" => (integralClosure ℤ_[p] E)
local instance : Algebra ℚ_[p] V := wittFractionPadicAlgebra p L

theorem residue_embedding [IsLocalRing S] [CharP (ResidueField S) p] (j : V →ₐ[ℚ_[p]] E) :
    Nonempty (L →+* ResidueField S) := by
  let : Algebra ℤ_[p] W := (zToWitt p L).toAlgebra
  let : Module.Finite ℤ_[p] W := finite_over_integers p L
  let g := j.toRingHom.comp (algebraMap W V)
  have hc : (algebraMap ℤ_[p] E).comp (RingHom.id ℤ_[p]) = g.comp (algebraMap ℤ_[p] W) := by
    apply RingHom.ext
    intro a
    change algebraMap ℤ_[p] E a = j (algebraMap W V (zToWitt p L a))
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E, ← j.commutes]
    exact congrArg j (rationalPadicMap_on_integers p L a)
  let f := g.codRestrict (integralClosure ℤ_[p] E) fun x =>
    IsIntegral.map_of_comp_eq (RingHom.id ℤ_[p]) g hc (IsIntegral.of_finite ℤ_[p] x)
  let ρ := (residue S).comp f
  let r : W →+* L := WittVector.constantCoeff
  have hz : RingHom.ker r ≤ RingHom.ker ρ := by
    rw [show RingHom.ker r = _ from WittVector.ker_constantCoeff,
      Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero]
  exact ⟨r.liftOfSurjective (WittVector.constantCoeff_surjective p) ⟨ρ,hz⟩⟩
end

#print axioms residue_embedding
end NewProof.Framed
