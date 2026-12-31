module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactGeneratorRelationGroup
public import CompactFiniteRelationRows
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section


/-! One finite collection of actual closed generator relation rows
detects the allowable generator tuples after any continuous scalar
change, with the same collection of rows for all coefficient rings. -/

noncomputable section

namespace LiftingAudit

open Matrix Topology Set

variable {R G ι J : Type*} [CommRing R] [Group G]
  [Fintype ι] [DecidableEq ι]

def rectangularLeftAction (ρ : G →* GL ι R) :
    G →* MulAut (Multiplicative (Matrix ι J R)) where
  toFun g := AddEquiv.toMultiplicative {
    toFun := fun M => (ρ g).val * M
    invFun := fun M => (ρ g)⁻¹.val * M
    left_inv := fun M => by
      change (ρ g)⁻¹.val * ((ρ g).val * M) = M
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    right_inv := fun M => by
      change (ρ g).val * ((ρ g)⁻¹.val * M) = M
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    map_add' := fun _ _ => Matrix.mul_add _ _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro M
    change Multiplicative.ofAdd ((ρ 1).val * M.toAdd) = M
    rw [map_one, Units.val_one, Matrix.one_mul]
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro M
    change Multiplicative.ofAdd ((ρ (g * h)).val * M.toAdd) =
      Multiplicative.ofAdd ((ρ g).val * ((ρ h).val * M.toAdd))
    rw [map_mul, Units.val_mul, Matrix.mul_assoc]

variable [TopologicalSpace G] [TopologicalSpace R] [IsTopologicalRing R]
  (ρ : G →* GL ι R) (hρ : Continuous ρ)

include hρ in
theorem rectangularLeftAction_continuous :
    Continuous (fun x : G × Multiplicative (Matrix ι J R) =>
      rectangularLeftAction ρ x.1 x.2) :=
  continuous_ofAdd.comp ((Units.continuous_val.comp (hρ.comp continuous_fst)).matrix_mul
    (continuous_toAdd.comp continuous_snd))

variable {I : Type*} [Fintype I] [DecidableEq I]
  [CompactSpace R] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  (g : I → G)

private def rectangularProjection (i : I) : Matrix ι (I × ι) R :=
  Matrix.of fun j s => if s = (i, j) then 1 else 0

local notation "A" => Matrix ι (I × ι) R
local notation "φ" => rectangularLeftAction (J := I × ι) ρ
local notation "a" => fun i => Multiplicative.ofAdd (rectangularProjection (R := R) (ι := ι) i)
local notation "L" => generatorRelationGroup φ (rectangularLeftAction_continuous ρ hρ) g a
local notation "q" => relationGroupProjection φ (rectangularLeftAction_continuous ρ hρ) g a

def actualRelationRows : Set ((I × ι) → R) :=
  {row | ∃ z : L, q z = 1 ∧ ∃ j : ι, row = z.val.left.toAdd j}

variable {S : Type*} [CommRing S] [Algebra R S]
  [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]

local notation "r" => algebraMap R S
local notation "V" => Matrix ι Unit S
local notation "ρS" => MonoidHom.comp (GeneralLinearGroup.map (algebraMap R S)) ρ

private def rectangularEvaluation (x : (I × ι) → S) :
    Multiplicative A →* Multiplicative V where
  toFun M := Multiplicative.ofAdd (M.toAdd.map r * Matrix.of (fun j _ => x j))
  map_one' := by
    let u : Matrix (I × ι) Unit S := Matrix.of fun j _ => x j
    change Multiplicative.ofAdd ((0 : A).map r * u) = 1
    simp
  map_mul' M N := by
    let u : Matrix (I × ι) Unit S := Matrix.of fun j _ => x j
    change Multiplicative.ofAdd ((M.toAdd + N.toAdd).map r * u) =
      Multiplicative.ofAdd (M.toAdd.map r * u + N.toAdd.map r * u)
    rw [Matrix.map_add r (map_add r), Matrix.add_mul]

omit [DecidableEq ι] [IsTopologicalRing R] [DecidableEq I] [CompactSpace R] [T2Space S] in
private theorem rectangularEvaluation_continuous (x : (I × ι) → S) (hr : Continuous r) :
    Continuous (rectangularEvaluation (R := R) x) := by
  have h : Continuous fun M : Multiplicative A => M.toAdd.map r :=
    continuous_matrix fun i j => hr.comp (continuous_toAdd.matrix_elem i j)
  exact continuous_ofAdd.comp (h.matrix_mul continuous_const)

omit [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  [TopologicalSpace G] [DecidableEq I] [CompactSpace G] [T2Space G] [IsTopologicalGroup G] in
private theorem rectangularEvaluation_equivariant (x : (I × ι) → S) (s : G) (M : Multiplicative A) :
    rectangularEvaluation x (φ s M) =
      rectangularLeftAction (J := Unit) ρS s (rectangularEvaluation x M) := by
  let u : Matrix (I × ι) Unit S := Matrix.of fun j _ => x j
  change Multiplicative.ofAdd (((ρ s).val * M.toAdd).map r * u) =
    Multiplicative.ofAdd ((ρ s).val.map r * (M.toAdd.map r * u))
  rw [Matrix.map_mul, Matrix.mul_assoc]

omit [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] in
private theorem rectangularEvaluation_projection (x : (I × ι) → S) (i : I) (j : ι) (u : Unit) :
    (rectangularEvaluation (R := R) x (a i)).toAdd j u = x (i, j) := by
  change ∑ k : I × ι, r (if k = (i, j) then 1 else 0) * x k = x (i, j)
  simp only [apply_ite r, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

include hρ in
theorem compact_matrix_generator_rows_iff
    (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)
    (hr : Continuous r) (x : (I × ι) → S) :
    (∃ f : G → V, Continuous f ∧ f 1 = 0 ∧
      (∀ s t, f (s * t) = f s + (ρS s).val * f t) ∧ ∀ i j u, f (g i) j u = x (i, j)) ↔
    ∀ row ∈ actualRelationRows ρ hρ g, relationRowEvaluation x row = 0 := by
  let e := rectangularEvaluation (R := R) x
  let ψ := rectangularLeftAction (J := Unit) ρS
  have he := rectangularEvaluation_continuous x hr
  let E : Multiplicative V ≃ₜ V :=
    ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  let : T2Space (Multiplicative V) := E.symm.t2Space
  let E₀ : Multiplicative A ≃ₜ A :=
    ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  let : CompactSpace A := by
    change CompactSpace (ι → (I × ι) → R)
    infer_instance
  let : CompactSpace (Multiplicative A) := E₀.symm.compactSpace
  have h₀ := relationGroup_evaluation_iff φ ψ (rectangularLeftAction_continuous ρ hρ) g a hg
    e he (rectangularEvaluation_equivariant ρ x)
  have hrow : (∀ z : L, q z = 1 → e z.val.left = 1) ↔
      ∀ row ∈ actualRelationRows ρ hρ g, relationRowEvaluation x row = 0 := by
    constructor
    · rintro hz row ⟨z, hq, j, rfl⟩
      exact congrArg (fun M : Multiplicative V => M.toAdd j ()) (hz z hq)
    · intro h z hq
      apply Multiplicative.toAdd.injective
      ext j u
      exact h _ ⟨z, hq, j, rfl⟩
  rw [← hrow, ← h₀]
  constructor
  · rintro ⟨f, hc, h1, hm, hgen⟩
    refine ⟨Multiplicative.ofAdd ∘ f, continuous_ofAdd.comp hc, h1, hm, ?_⟩
    intro i
    apply Multiplicative.toAdd.injective
    ext j u
    exact (hgen i j u).trans (rectangularEvaluation_projection x i j u).symm
  · rintro ⟨f, hc, h1, hm, hgen⟩
    refine ⟨Multiplicative.toAdd ∘ f, continuous_toAdd.comp hc, h1, hm, ?_⟩
    intro i j u
    exact (congrArg (fun M : Multiplicative V => M.toAdd j u) (hgen i)).trans
      (rectangularEvaluation_projection x i j u)

include hρ in
theorem exists_finite_compact_matrix_generator_rows [IsNoetherianRing R]
    (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤) :
    ∃ T : Finset ((I × ι) → R), (T : Set ((I × ι) → R)) ⊆ actualRelationRows ρ hρ g ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S],
        Continuous (algebraMap R S) → ∀ x : (I × ι) → S,
        (∃ f : G → Matrix ι Unit S, Continuous f ∧ f 1 = 0 ∧
          (∀ s t, f (s * t) = f s + (GeneralLinearGroup.map (algebraMap R S) (ρ s)).val * f t) ∧
          ∀ i j u, f (g i) j u = x (i, j)) ↔
        ∀ row ∈ T, relationRowEvaluation x row = 0 := by
  obtain ⟨T, hT, hspan⟩ := exists_finset_spanning_relation_rows (R := R) (actualRelationRows ρ hρ g)
  refine ⟨T, hT, fun S _ _ _ _ _ hr x => ?_⟩
  exact (compact_matrix_generator_rows_iff ρ hρ g hg hr x).trans
    (relationRowEvaluation_zero_iff _ T hT hspan x)

#print axioms compact_matrix_generator_rows_iff
#print axioms exists_finite_compact_matrix_generator_rows

end LiftingAudit
