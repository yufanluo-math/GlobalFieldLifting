module

public import Unconditional.EulerOne
public import Unconditional.EulerTwo
public import GlobalProof.LocalClosureCompletion
public import GroundTheory.ProfiniteCohomology.LocalEulerCharacteristic.EulerCharGaloisOfCardEq

@[expose] public section


/-!
# Local Euler characteristic at function-field primes

A unit in the valuation ring gives a nonzero element of the residue
field of the completion. The local Euler characteristic theorem therefore
gives the required numerical identity for any finite discrete module of
order prime to the residue characteristic.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open GroundTheory.ProfCoh ValuativeRel
attribute [local instance 2000] Rep.hV2
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

theorem count {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (A : Rep (ULift.{0} ℤ) Gal(E/F)) [IsDiscreteRep A] [Finite A]
    (hres : (Nat.card A : 𝓀[F]) ≠ 0) :
    Finite (cohomology A 2) ∧
    Nat.card (cohomology A 1) = Nat.card (cohomology A 2) * Nat.card (cohomology A 0) := by
  have hA : (Nat.card A : F) ≠ 0 := natCast_ne_zero_of_residueField hres
  let : Finite (cohomology A 1) := finite_cohomology_localField A hA 1
  refine ⟨finite_cohomology_localField A hA 2, ?_⟩
  have hE := card_cohomology_mul_div_eq (Ksep := E) A hA
  rw [card_quotient_span_natCast_eq_one hres, Nat.cast_one, inv_one] at hE
  have hden : (Nat.card (cohomology A 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := (div_eq_iff hden).mp hE
  rw [one_mul] at h
  rw [mul_comm]
  exact_mod_cast h.symm

variable {K : Type} [Field K] {v : FinPrime K}
theorem residue_ne (M : LocalModel (base v)) {n : ℕ} (hu : IsUnit (n : v.val)) :
    (n : 𝓀[M.F]) ≠ 0 := by
  simpa only [map_natCast] using
    (hu.map (M.comparison.residue.toRingHom.comp (IsLocalRing.residue v.val))).ne_zero

theorem of_model (M : LocalModel (base v)) (T : NewProof.Selmer.Action ℤ (localGroup v))
    (fin : Finite T.M) (hu : IsUnit (Nat.card T.M : v.val)) :
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0 := by
  let C := M.comparison
  let A := rep T C.e C.he
  let : Finite A := fin
  obtain ⟨f,h⟩ := count A (residue_ne M hu)
  let u := one T C.e C.he C.continuous_symm
  let w := two T C.e C.he C.continuous_symm
  let t := zero T C.e C.he
  refine ⟨Finite.of_injective w w.injective, ?_⟩
  rw [Nat.card_congr u.toEquiv, Nat.card_congr w.toEquiv, Nat.card_congr t.toEquiv]
  exact h

variable (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
include F₀ in
theorem localEuler (v : FinPrime K) (T : NewProof.Selmer.Action ℤ (localGroup v))
    (fin : Finite T.M) (hu : IsUnit (Nat.card T.M : v.val)) :
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0 :=
  of_model (actualModel F₀ (base v)) T fin hu

#print axioms of_model
#print axioms localEuler
end GlobalProof.FF.Euler
end
