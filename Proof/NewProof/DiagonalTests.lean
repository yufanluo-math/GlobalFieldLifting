module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactMatrixRelationRows

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Uniform annihilators with arbitrary linear tests

This supplements the compact generator relation argument in the earlier proof.
A test at an arbitrary group element can be represented on the generators by a
single integral row, uniformly under continuous changes of coefficient ring.
Combining all these rows with the relation rows gives the tested complex.
-/

noncomputable section
namespace NewProof.Diagonal
open Matrix LiftingAudit Topology Set

universe u

variable {R G ι I : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I]
  [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace R] [CompactSpace R]
  (ρ : G →* GL ι R) (g : I → G)
  (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)

abbrev CoeffRep (S : Type*) [CommRing S] [Algebra R S] : G →* GL ι S :=
  (GeneralLinearGroup.map (algebraMap R S)).comp ρ

abbrev Cocycle (S : Type*) [CommRing S] [Algebra R S] [TopologicalSpace S]
    (f : G → Matrix ι Unit S) : Prop :=
  Continuous f ∧ f 1 = 0 ∧ ∀ s t, f (s * t) = f s + (CoeffRep ρ S s).val * f t

def table {S : Type*} (f : G → Matrix ι Unit S) : Matrix (I × ι) Unit S :=
  Matrix.of fun ij u => f (g ij.1) ij.2 u

/-- Evaluation at `s` in terms of generator values. The same matrix works for
all continuous cocycles and all continuous coefficient changes in the chosen universe. -/
def Represents (s : G) (M : Matrix ι (I × ι) R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S], Continuous (algebraMap R S) →
    ∀ f : G → Matrix ι Unit S, Cocycle ρ S f →
      f s = M.map (algebraMap R S) * table g f

omit [DecidableEq I] [IsTopologicalGroup G] [CompactSpace R] in
theorem represents_closed :
    IsClosed {p : G × Matrix ι (I × ι) R | Represents.{u} ρ g p.1 p.2} := by
  simp only [Represents, Set.ofPred_forall]
  refine isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun hr => isClosed_iInter fun f => isClosed_iInter fun hf => ?_
  exact isClosed_eq (hf.1.comp continuous_fst)
    ((continuous_matrix fun i j => hr.comp (continuous_snd.matrix_elem i j)).matrix_mul
      continuous_const)

include hg in
theorem exists_represents (s : G) : ∃ M, Represents.{u} ρ g s M := by
  classical
  let P := Matrix ι (I × ι) R
  let U : Subgroup G := {
    carrier := {x | ∃ M : P, Represents.{u} ρ g x M}
    one_mem' := by
      refine ⟨0, ?_⟩
      intro S _ _ _ _ _ _ f hf
      simp [hf.2.1]
    mul_mem' := by
      rintro a b ⟨M, hM⟩ ⟨N, hN⟩
      refine ⟨M + (ρ a).val * N, ?_⟩
      intro S _ _ _ _ _ hr f hf
      rw [hf.2.2, hM S hr f hf, hN S hr f hf, Matrix.map_add _ (map_add _),
        Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc]
      rfl
    inv_mem' := by
      rintro a ⟨M, hM⟩
      refine ⟨-((ρ a⁻¹).val * M), ?_⟩
      intro S _ _ _ _ _ hr f hf
      have he := hf.2.2 a⁻¹ a
      rw [inv_mul_cancel, hf.2.1, hM S hr f hf] at he
      rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.neg_mul, Matrix.mul_assoc]
      exact eq_neg_of_add_eq_zero_left he.symm }
  have hclosed : IsClosed (U : Set G) := by
    let : CompactSpace P := by
      change CompactSpace (ι → (I × ι) → R)
      infer_instance
    have he : (U : Set G) = Prod.fst '' {p : G × P | Represents.{u} ρ g p.1 p.2} := by
      ext x
      constructor
      · rintro ⟨M, hM⟩
        exact ⟨(x, M), hM, rfl⟩
      · rintro ⟨⟨a, M⟩, hM, rfl⟩
        exact ⟨M, hM⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (represents_closed ρ g)
  have hgen : Set.range g ⊆ U := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Matrix.of fun j k => if k = (i, j) then 1 else 0, ?_⟩
    intro S _ _ _ _ _ hr f hf
    ext j v
    simp [Matrix.mul_apply, table, ite_mul]
  have hu := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le U).mpr hgen) hclosed
  exact hu (hg.symm ▸ Subgroup.mem_top s)

def Passes {S : Type*} [CommRing S] [Algebra R S]
    (tests : Set (G × (ι → R))) (f : G → Matrix ι Unit S) : Prop :=
  ∀ t ∈ tests, ∑ j, algebraMap R S (t.2 j) * f t.1 j () = 0

def testRows (tests : Set (G × (ι → R))) : Set ((I × ι) → R) :=
  {r | ∃ t ∈ tests, ∃ M, Represents.{u} ρ g t.1 M ∧ r = t.2 ᵥ* M}

include hg in
theorem testRows_iff (tests : Set (G × (ι → R))) {S : Type u} [CommRing S] [Algebra R S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (hr : Continuous (algebraMap R S))
    {x : (I × ι) → S} {f : G → Matrix ι Unit S} (hf : Cocycle ρ S f)
    (hx : ∀ i j v, f (g i) j v = x (i,j)) :
    Passes tests f ↔ ∀ r ∈ testRows.{u} ρ g tests, relationRowEvaluation x r = 0 := by
  have eval (t : G × (ι → R)) (M : Matrix ι (I × ι) R) (hM : Represents.{u} ρ g t.1 M) :
      relationRowEvaluation x (t.2 ᵥ* M) = ∑ j, algebraMap R S (t.2 j) * f t.1 j () := by
    rw [hM S hr f hf]
    change (∑ k, algebraMap R S (∑ j, t.2 j * M j k) * x k) = _
    simp only [map_sum, map_mul, Finset.sum_mul, Matrix.mul_apply, Matrix.map_apply, table,
      Matrix.of_apply, hx, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  constructor
  · rintro hp r ⟨t, ht, M, hM, rfl⟩
    exact (eval t M hM).trans (hp t ht)
  · intro h t ht
    obtain ⟨M, hM⟩ := exists_represents.{u} ρ g hg t.1
    exact (eval t M hM).symm.trans (h _ ⟨t, ht, M, hM, rfl⟩)

end NewProof.Diagonal
