module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GlobalProof.OCFrobenius
public import GlobalProof.OCEventualCyclotomicImage

@[expose] public section


/-!
# §2.2. Openness from a single Frobenius value

This argument is valid for a compact Galois group in any characteristic
as soon as the actual cyclotomic character takes a natural value q > 1.
It applies to the arithmetic group of a function field. Its geometric
subgroup would not satisfy that hypothesis. The powers calculation in
the companion files works at 2 by going to principal units modulo 4.
-/
noncomputable section
namespace GlobalProof
open NewProof.Cyclotomic OC.EventualCyclotomicImage OC.PadicPrincipalUnitClosure

variable (p : ℕ) [Fact p.Prime]

theorem open_image_of_frobenius {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] (χ : G →* ℤ_[p]ˣ)
    (hc : Continuous χ) (hf : ∃ g : G, ∃ q : ℕ, 1 < q ∧ (χ g : ℤ_[p]) = q)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    IsOpen (H.map χ : Set ℤ_[p]ˣ) ∧
    ∃ b : ℕ, ∀ a ≥ b, ∃ g ∈ H, (χ g : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a := by
  obtain ⟨g,q,hq,hg⟩ := hf
  let : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen _ hH
  have hindex : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite (H := H)
  obtain ⟨m,hm,hle⟩ := principalKernel_le_image_of_finiteIndex p χ hc H
    (Subgroup.isClosed_of_isOpen H hH) hindex g q hq hg
  refine ⟨Subgroup.isOpen_mono hle (isOpen_principalKernel p m), m, fun a ha => ?_⟩
  obtain ⟨u,hu,hval⟩ := exists_unit_in_principalKernel p hm ha
  obtain ⟨g',hg',rfl⟩ := hle hu
  exact ⟨g',hg',hval⟩

theorem lemma_2_1_of_frobenius (K : Type*) [Field K]
    [CompactSpace (Gal(AlgebraicClosure K/K))]
    (hf : ∃ g : Gal(AlgebraicClosure K/K), ∃ q : ℕ, 1 < q ∧ (epsilon p K g : ℤ_[p]) = q)
    (H : Subgroup (Gal(AlgebraicClosure K/K))) (hH : IsOpen (H : Set (Gal(AlgebraicClosure K/K)))) :
    IsOpen (H.map (epsilon p K) : Set ℤ_[p]ˣ) ∧
    ∃ b : ℕ, ∀ a ≥ b, ∃ g ∈ H, (epsilon p K g : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a :=
  open_image_of_frobenius p (epsilon p K)
    (cyclotomicCharacter.continuous p K (AlgebraicClosure K)) hf H hH

/-- Lemma 2.1 over a global function field, with no premise concerning
constants, Frobenius, cyclotomic image, or compactness. Only the finite
extension structure over a rational function field is required. -/
theorem lemma_2_1 (F K : Type) [Field F] [Finite F] [Field K]
    [Algebra (RatFunc F) K] [FunctionField F K] (hne : ringChar K ≠ p)
    (H : Subgroup (Gal(AlgebraicClosure K/K))) (hH : IsOpen (H : Set (Gal(AlgebraicClosure K/K)))) :
    IsOpen (H.map (epsilon p K) : Set ℤ_[p]ˣ) ∧
    ∃ b : ℕ, ∀ a ≥ b, ∃ g ∈ H, (epsilon p K g : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a := by
  let : CompactSpace (Gal(AlgebraicClosure K/K)) := ag_compact K
  have hp : (p : K) ≠ 0 := fun h => hne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)
  exact lemma_2_1_of_frobenius p K (OC.exists_integer_value p F K hp) H hH

/-- A finite tuple of constraints can be imposed at the same time as
the deep cyclotomic value. In §8 take the product of the residual
representation and the determinant. -/
theorem deep_value_in_kernel (F K : Type) [Field F] [Finite F] [Field K]
    [Algebra (RatFunc F) K] [FunctionField F K] (hne : ringChar K ≠ p)
    {A : Type*} [Group A] (f : Gal(AlgebraicClosure K/K) →* A) (hf : IsLocallyConstant f) :
    ∃ b : ℕ, ∀ a ≥ b, ∃ g, f g = 1 ∧ (epsilon p K g : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a :=
  (lemma_2_1 p F K hne f.ker (hf.isOpen_fiber 1)).2

#print axioms lemma_2_1
#print axioms deep_value_in_kernel
#print axioms open_image_of_frobenius
#print axioms lemma_2_1_of_frobenius
end GlobalProof
end
