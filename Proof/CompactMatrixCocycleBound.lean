module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactMatrixRelationRows
public import CompactMatrixCoboundaries
public import DVRComplexUniformBound
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section


/-! The finite generator relation matrix yields a common annihilator
for actual continuous first cocycles under all continuous scalar changes. -/

noncomputable section

namespace LiftingAudit

open Matrix Topology Set

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

section Coboundary

variable {S : Type*} [CommRing S] (σ : G →* GL ι S) (v : ι → S)

def matrixCoboundaryFunction (s : G) : Matrix ι Unit S :=
  (σ s).val * Matrix.replicateCol Unit v - Matrix.replicateCol Unit v

theorem matrixCoboundaryFunction_continuous [TopologicalSpace G] [TopologicalSpace S]
    [IsTopologicalRing S] (hσ : Continuous σ) :
    Continuous (matrixCoboundaryFunction σ v) :=
  ((Units.continuous_val.comp hσ).matrix_mul continuous_const).sub continuous_const

theorem matrixCoboundaryFunction_one : matrixCoboundaryFunction σ v 1 = 0 := by
  rw [matrixCoboundaryFunction, map_one, Units.val_one, Matrix.one_mul, sub_self]

theorem matrixCoboundaryFunction_mul (s t : G) :
    matrixCoboundaryFunction σ v (s * t) =
      matrixCoboundaryFunction σ v s + (σ s).val * matrixCoboundaryFunction σ v t := by
  simp only [matrixCoboundaryFunction, map_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_sub]
  abel

end Coboundary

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
theorem exists_uniform_matrix_cocycle_bound (π : R) (hπ : Irreducible π)
    (hE : Continuous (algebraMap R E))
    (hrational : ∀ f : G → Matrix ι Unit E, Continuous f → f 1 = 0 →
      (∀ s t, f (s * t) = f s + (GeneralLinearGroup.map (algebraMap R E) (ρ s)).val * f t) →
      ∃ v : ι → E, ∀ s, f s =
        matrixCoboundaryFunction ((GeneralLinearGroup.map (algebraMap R E)).comp ρ) v s) :
    ∃ b : ℕ, ∀ {S : Type u} [CommRing S] [Algebra R S] [TopologicalSpace S]
      [IsTopologicalRing S] [T2Space S], Continuous (algebraMap R S) →
      ∀ f : G → Matrix ι Unit S, Continuous f → f 1 = 0 →
      (∀ s t, f (s * t) = f s + (GeneralLinearGroup.map (algebraMap R S) (ρ s)).val * f t) →
      ∃ v : ι → S, ∀ s, (algebraMap R S π) ^ b • f s =
        matrixCoboundaryFunction ((GeneralLinearGroup.map (algebraMap R S)).comp ρ) v s := by
  classical
  obtain ⟨T, hT, hspan⟩ := exists_finset_spanning_relation_rows (R := R) (actualRelationRows ρ hρ g)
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
        (∀ s t, f (s * t) = f s + (σ S s).val * f t) ∧ ∀ i j u, f (g i) j u = x (i, j) := by
    have h0 : B.map (algebraMap R S) *ᵥ x = 0 ↔
        ∀ row ∈ T, relationRowEvaluation x row = 0 := by
      constructor
      · intro h row hr
        exact congrArg (fun y : T → S => y ⟨row, hr⟩) h
      · intro h
        exact funext fun t => h t.val t.prop
    exact h0.trans ((relationRowEvaluation_zero_iff _ T hT hspan x).symm.trans
      ((compact_matrix_generator_rows_iff ρ hρ g hg hS x).symm))
  have hExact : LinearMap.range (A.map (algebraMap R E)).toLin' =
      LinearMap.ker (B.map (algebraMap R E)).toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (hRows E hE ((A.map (algebraMap R E)) *ᵥ v)).mpr
      let F := matrixCoboundaryFunction (σ E) v
      refine ⟨F, matrixCoboundaryFunction_continuous _ _ (hcont E hE),
        matrixCoboundaryFunction_one _ _, matrixCoboundaryFunction_mul _ _, ?_⟩
      intro i j u
      cases u
      exact (matrixGeneratorBoundary_mulVec ρ g (algebraMap R E) v i j).symm
    · intro x hx
      obtain ⟨f, hf, h1, hm, he⟩ := (hRows E hE x).mp (LinearMap.mem_ker.mp hx)
      obtain ⟨v, hv⟩ := hrational f hf h1 hm
      refine ⟨v, ?_⟩
      funext ⟨i, j⟩
      rw [show (A.map (algebraMap R E)).toLin' v (i, j) =
        matrixCoboundaryFunction (σ E) v (g i) j () from
          matrixGeneratorBoundary_mulVec ρ g (algebraMap R E) v i j, ← hv]
      exact he i j ()
  obtain ⟨b, hb⟩ := uniform_dvr_matrix_kernel_annihilator π hπ A B hExact
  refine ⟨b, fun {S} _ _ _ _ _ hS f hf h1 hm => ?_⟩
  let x (a : I × ι) := f (g a.1) a.2 ()
  have hx : B.map (algebraMap R S) *ᵥ x = 0 :=
    (hRows S hS x).mpr ⟨f, hf, h1, hm, fun i j u => by cases u; rfl⟩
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

#print axioms exists_uniform_matrix_cocycle_bound

end LiftingAudit
