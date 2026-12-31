module
public import Mathlib
public import Unconditional.CurveMain

@[expose] public section

/-!
# A closed formulation of lifting over global function fields

This file imports only Mathlib. It can be elaborated in a clean project
before any lifting declarations or instances are available. The residue
field of the given representation carries the discrete topology.
-/
noncomputable section
namespace LiftingClaim
set_option autoImplicit false
open Matrix IsLocalRing
open scoped MatrixGroups Padic TensorProduct
set_option maxRecDepth 11000
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 430000
set_option Elab.async false

def functionFieldLifting : Prop :=
  ∀ (K : Type) [Field K],
  (∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra (RatFunc F) K),
     FiniteDimensional (RatFunc F) K) →
  ∀ (k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p],
  ringChar K ≠ p →
  ∀ n : ℕ,
  letI : TopologicalSpace k := ⊥
  ∀ ρ₀ : Field.absoluteGaloisGroup K →* GL (Fin n) k, Continuous ρ₀ →
  ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (FractionRing (WittVector p k)) E)
    (_ : Algebra ℚ_[p] (FractionRing (WittVector p k))) (_ : Algebra ℚ_[p] E) (_ : Algebra ℤ_[p] E),
    IsLocalization.Away ((p) : (WittVector p k)) (FractionRing (WittVector p k)) ∧
    Module.Finite ℚ_[p] (FractionRing (WittVector p k)) ∧ Module.Finite (FractionRing (WittVector p k)) E ∧ Module.Finite ℚ_[p] E ∧
    IsScalarTower ℚ_[p] (FractionRing (WittVector p k)) E ∧ IsScalarTower ℤ_[p] ℚ_[p] E ∧
    let R := ↥(integralClosure ℤ_[p] E)
    ∃ (_ : IsDiscreteValuationRing R),
      letI : TopologicalSpace R := (maximalIdeal R).adicTopology
      IsAdicComplete (maximalIdeal R) R ∧ Module.Finite ℤ_[p] R ∧
      Finite (ResidueField R) ∧ CharP (ResidueField R) (p) ∧
      ∃ (j : (WittVector p k) →+* R) (i : k →+* ResidueField R)
        (ρ : Field.absoluteGaloisGroup K →* GL (Fin n) R),
        Function.Injective j ∧ Function.Injective i ∧
        (∀ x : (WittVector p k), algebraMap R E (j x) = algebraMap (FractionRing (WittVector p k)) E (algebraMap (WittVector p k) (FractionRing (WittVector p k)) x)) ∧
        (∀ x : (WittVector p k), residue R (j x) = i (WittVector.constantCoeff x)) ∧
        Continuous ρ ∧
        (∀ g, ∀ a b : Fin n, residue R ((ρ g).val a b) = i ((ρ₀ g).val a b)) ∧
        (letI : Algebra k (ResidueField R) := i.toAlgebra
         ∃ e : (ResidueField R ⊗[k] (Fin n → k)) ≃ₗ[ResidueField R] (Fin n → ResidueField R),
           (∀ t x a, e (t ⊗ₜ[k] x) a = i (x a) * t) ∧
           ∀ g z, e ((Matrix.toLin' (ρ₀ g).val).baseChange (ResidueField R) z) =
             Matrix.toLin' (GeneralLinearGroup.map (residue R) (ρ g)).val (e z)) ∧
        ∃ S : Finset {v : ValuationSubring K // v ≠ ⊤}, S.Nonempty ∧ ∀ v ∉ S,
          ∀ w : ValuationSubring (AlgebraicClosure K),
            w.comap (algebraMap K (AlgebraicClosure K)) = v.val →
            ∀ g : w.decompositionSubgroup K, g ∈ w.inertiaSubgroup K → ρ g.val = 1

end LiftingClaim
end

/-! The proposition was elaborated in Claim.lean, using Mathlib alone. -/
namespace LiftingClaim
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 430000
set_option Elab.async false

theorem proved : functionFieldLifting := by
  intro K _ hK k _ _ p _ _ hne n
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  intro ρ₀ cont
  exact GlobalProof.FF.theorem_1_1_cross_characteristic hK hne cont

end LiftingClaim

#print axioms LiftingClaim.proved
