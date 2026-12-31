module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.DiagonalBound
public import NewProof.DiagonalInvariantBound
public import NewProof.DiagonalBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Applying the tested generator complex to the scalar quotient
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix LiftingAudit IsLocalRing

universe u
variable {n I : Type*} [Fintype n] [DecidableEq n]
  {R E : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  (π : R) (hπ : Irreducible π) (H : Subgroup (GL n R))

def UniformInvariants (π : R) (H : Subgroup (GL n R)) (c : ℕ) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (X : Matrix n n S),
    (∀ g : H, Congr (ad (inclusion H (algebraMap R S) g) X) X) →
    Congr ((algebraMap R S π)^c • X) 0

include hπ in
theorem integral_fixed (E : Type u) [Field E] [Algebra R E] [IsFractionRing R E]
    [Infinite R] (e : n) (hH : principalSL π ≤ H) : ∃ c, UniformInvariants π H c := by
  let A := fun g : H => (representation e H g).val
  have hf : ∀ x ∈ Fixed A E, x = 0 := by
    intro x hx
    have hv := (fixed_iff (H := H) e (sectionM e x)).mp (by rw [project_sectionM]; exact hx)
    have hmem : π ∈ maximalIdeal R := (mem_maximalIdeal π).mpr hπ.not_isUnit
    have hi := IsFractionRing.injective R E
    have hz := invariants hi hmem ((map_ne_zero_iff _ hi).mpr hπ.ne_zero) hH _ hv
    simpa only [project_sectionM, map_zero] using (project_eq_iff e).mpr hz
  obtain ⟨c, hc⟩ := uniform_fixed_bound π hπ A hf
  refine ⟨c, fun S _ _ X hX => ?_⟩
  apply (project_eq_iff e).mp
  rw [map_smul, map_zero]
  exact hc S _ ((fixed_iff (H := H) e X).mpr hX)

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

def UniformCocycles (π : R) (H : Subgroup (GL n R)) (b : ℕ) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S], Continuous (algebraMap R S) →
    ∀ f : H → Matrix n n S, Continuous f → Crossed (inclusion H (algebraMap R S)) f →
      Tests π f → ∃ B : Matrix n n S, ∀ g : H,
        Congr ((algebraMap R S π)^b • f g) (boundary (inclusion H (algebraMap R S)) B g)

include hπ in
theorem integral_tested [CompactSpace H] [Fintype I] [DecidableEq I] (e : n)
    (g : I → H) (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)
    (hE : Continuous (algebraMap R E))
    (hrat : ∀ f : H → Matrix n n E, Continuous f → Crossed (inclusion H (algebraMap R E)) f →
      Tests π f → ∃ B : Matrix n n E, ∀ a : H, Congr (f a) (boundary (inclusion H (algebraMap R E)) B a)) :
    ∃ b, UniformCocycles π H b := by
  let ρ := representation e H
  have hrat' (F : H → Matrix (Idx e) Unit E) (hF : Continuous F) (_h1 : F 1 = 0)
      (hm : ∀ a b, F (a*b) = F a + (CoeffRep ρ E a).val * F b)
      (ht : Passes (rows e π H) F) :
      ∃ v, ∀ a, F a = matrixCoboundaryFunction (CoeffRep ρ E) v a := by
    have ht' : Tests π (rep e ∘ F) := by
      apply (passes_iff e π _).mp
      simpa only [Function.comp_def, col_rep] using ht
    obtain ⟨B, hB⟩ := hrat _ ((continuous_rep e).comp hF) (rep_crossed e hm) ht'
    refine ⟨project e B, fun a => ?_⟩
    have he := (col_congr e).mpr (hB a)
    simp only [Function.comp_apply, col_rep, boundary, col_sub, col_ad] at he
    change F a = (CoeffRep (representation e H) E a).val * col e B - col e B
    rw [coord_change]
    exact he
  obtain ⟨b, hb⟩ := uniform_tested_bound ρ (continuous_representation e) g hg π hπ hE
    (rows e π H) (passes_boundaries e π) hrat'
  refine ⟨b, fun S _ _ _ _ _ hS f hf hcross ht => ?_⟩
  have h1 : (col e ∘ f) 1 = 0 := ((col_congr e).mpr hcross.one).trans (col_zero e)
  obtain ⟨v, hv⟩ := hb hS (col e ∘ f) ((continuous_col e).comp hf) h1
    (col_crossed e hcross) ((passes_iff e π f).mpr ht)
  refine ⟨sectionM e v, fun a => (col_congr e).mp ?_⟩
  rw [col_smul, col_boundary]
  exact hv a

#print axioms integral_fixed
#print axioms integral_tested
end NewProof.Diagonal
