module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactMatrixCocycleBound
public import NewProof.DiagonalTests

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Tested compact cocycles

The generator complex and contraction steps extend the proof of
`LiftingAudit.exists_uniform_matrix_cocycle_bound`. The extra row equations
in this file may come from infinitely many different group elements.
-/
noncomputable section
namespace NewProof.Diagonal
open LiftingAudit Matrix Topology Set

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

universe u

variable {R I : Type*} {E : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [Fintype I] [DecidableEq I]
  (ρ : G →* GL ι R) (hρ : Continuous ρ)
  (g : I → G) (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)

include hρ hg in
theorem uniform_tested_bound (π : R) (hπ : Irreducible π)
    (hE : Continuous (algebraMap R E))
    (tests : Set (G × (ι → R)))
    (hcob : ∀ v : ι → E, Passes tests (matrixCoboundaryFunction (CoeffRep ρ E) v))
    (hrational : ∀ f : G → Matrix ι Unit E, Continuous f → f 1 = 0 →
      (∀ s t, f (s * t) = f s + (GeneralLinearGroup.map (algebraMap R E) (ρ s)).val * f t) →
      Passes tests f → ∃ v : ι → E, ∀ s, f s =
        matrixCoboundaryFunction ((GeneralLinearGroup.map (algebraMap R E)).comp ρ) v s) :
    ∃ b : ℕ, ∀ {S : Type u} [CommRing S] [Algebra R S] [TopologicalSpace S]
      [IsTopologicalRing S] [T2Space S], Continuous (algebraMap R S) →
      ∀ f : G → Matrix ι Unit S, Continuous f → f 1 = 0 →
      (∀ s t, f (s * t) = f s + (GeneralLinearGroup.map (algebraMap R S) (ρ s)).val * f t) →
      Passes tests f → ∃ v : ι → S, ∀ s, (algebraMap R S π) ^ b • f s =
        matrixCoboundaryFunction ((GeneralLinearGroup.map (algebraMap R S)).comp ρ) v s := by
  classical
  let rows := actualRelationRows ρ hρ g ∪ testRows.{u} ρ g tests
  obtain ⟨T, hT, hspan⟩ := exists_finset_spanning_relation_rows (R := R) rows
  let A := matrixGeneratorBoundary ρ g
  let B : Matrix T (I × ι) R := Matrix.of fun t j => t.val j
  let σ (S : Type u) [CommRing S] [Algebra R S] := (GeneralLinearGroup.map (algebraMap R S)).comp ρ
  have hcont (S : Type u) [CommRing S] [Algebra R S] [TopologicalSpace S] [IsTopologicalRing S]
      (hS : Continuous (algebraMap R S)) : Continuous (σ S) :=
    hS.generalLinearGroup_map.comp hρ
  have hRows (S : Type u) [CommRing S] [Algebra R S] [TopologicalSpace S] [IsTopologicalRing S]
      [T2Space S] (hS : Continuous (algebraMap R S)) (x : (I × ι) → S) :
      B.map (algebraMap R S) *ᵥ x = 0 ↔
      ∃ f : G → Matrix ι Unit S, Continuous f ∧ f 1 = 0 ∧
        (∀ s t, f (s * t) = f s + (σ S s).val * f t) ∧
        Passes tests f ∧ ∀ i j u, f (g i) j u = x (i, j) := by
    have h0 : B.map (algebraMap R S) *ᵥ x = 0 ↔
        ∀ row ∈ T, relationRowEvaluation x row = 0 := by
      constructor
      · intro h row hr
        exact congrArg (fun y : T → S => y ⟨row, hr⟩) h
      · intro h
        exact funext fun t => h t.val t.prop
    rw [h0, ← relationRowEvaluation_zero_iff rows T hT hspan x]
    have hrel := compact_matrix_generator_rows_iff ρ hρ g hg hS x
    constructor
    · intro h
      obtain ⟨f, hf, h1, hm, hx⟩ := hrel.mpr (fun a ha => h a (Or.inl ha))
      have ht := (testRows_iff ρ g hg tests hS (f := f) ⟨hf, h1, hm⟩ hx).mpr
        (fun a ha => h a (Or.inr ha))
      exact ⟨f, hf, h1, hm, ht, hx⟩
    · rintro ⟨f, hf, h1, hm, ht, hx⟩ a (ha|ha)
      · exact hrel.mp ⟨f, hf, h1, hm, hx⟩ a ha
      · exact (testRows_iff ρ g hg tests hS (f := f) ⟨hf, h1, hm⟩ hx).mp ht a ha
  have hExact : LinearMap.range (A.map (algebraMap R E)).toLin' =
      LinearMap.ker (B.map (algebraMap R E)).toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (hRows E hE ((A.map (algebraMap R E)) *ᵥ v)).mpr
      let F := matrixCoboundaryFunction (σ E) v
      refine ⟨F, matrixCoboundaryFunction_continuous _ _ (hcont E hE),
        matrixCoboundaryFunction_one _ _, matrixCoboundaryFunction_mul _ _, hcob v, ?_⟩
      intro i j u
      cases u
      exact (matrixGeneratorBoundary_mulVec ρ g (algebraMap R E) v i j).symm
    · intro x hx
      obtain ⟨f, hf, h1, hm, ht, he⟩ := (hRows E hE x).mp (LinearMap.mem_ker.mp hx)
      obtain ⟨v, hv⟩ := hrational f hf h1 hm ht
      refine ⟨v, ?_⟩
      funext ⟨i, j⟩
      rw [show (A.map (algebraMap R E)).toLin' v (i, j) =
        matrixCoboundaryFunction (σ E) v (g i) j () from
          matrixGeneratorBoundary_mulVec ρ g (algebraMap R E) v i j, ← hv]
      exact he i j ()
  obtain ⟨b, hb⟩ := uniform_dvr_matrix_kernel_annihilator π hπ A B hExact
  refine ⟨b, fun {S} _ _ _ _ _ hS f hf h1 hm ht => ?_⟩
  let x (a : I × ι) := f (g a.1) a.2 ()
  have hx : B.map (algebraMap R S) *ᵥ x = 0 :=
    (hRows S hS x).mpr ⟨f, hf, h1, hm, ht, fun i j u => by cases u; rfl⟩
  obtain ⟨v, hv⟩ := hb (algebraMap R S) x hx
  let c := (algebraMap R S π) ^ b
  let f₀ (s : G) := c • f s
  let f₁ := matrixCoboundaryFunction (σ S) v
  have hc : Continuous f₀ := hf.const_smul c
  have h0 : f₀ 1 = 0 := by simp [f₀, h1]
  have hprod (s t : G) : f₀ (s * t) = f₀ s + (σ S s).val * f₀ t := by
    change c • f (s * t) = c • f s + (GeneralLinearGroup.map (algebraMap R S) (ρ s)).val * (c • f t)
    rw [hm, smul_add, Matrix.mul_smul]
  have hagree (i : I) : f₀ (g i) = f₁ (g i) := by
    ext j u
    cases u
    have he := congrArg (fun y : (I × ι) → S => y (i, j)) hv
    rw [matrixGeneratorBoundary_mulVec ρ g (algebraMap R S) v i j] at he
    exact he.symm
  have h := matrixCocycle_eq_of_topological_generators g (σ S) hg f₀ f₁ hc
    (matrixCoboundaryFunction_continuous _ _ (hcont S hS)) h0
    (matrixCoboundaryFunction_one _ _) hprod (matrixCoboundaryFunction_mul _ _) hagree
  exact ⟨v, congrFun h⟩

#print axioms uniform_tested_bound

end NewProof.Diagonal
