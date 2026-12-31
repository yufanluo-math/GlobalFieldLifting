module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalPresentation
public import NewProof.LocalStabilizer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Passage to the p-primary part of tame inertia

At stage n we retain wild inertia and the pⁿ-th powers of
inertia. Their closed subgroup decreases to the desired kernel.
-/
noncomputable section
namespace NewProof.Selmer.Primary
open Local
set_option maxHeartbeats 180000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Subgroup G} {φ τ : G} {q p : ℕ} (D : Local.Presentation I φ τ q)

def generators (p n : ℕ) : Set G :=
  {x | x ∈ D.W ∨ ∃ y ∈ I, y^(p^n) = x}

def stage (p n : ℕ) : Subgroup G :=
  (Subgroup.closure (generators D p n)).topologicalClosure

def kernel (p : ℕ) : Subgroup G := ⨅ n, stage D p n

lemma antitone (p : ℕ) : Antitone (stage D p) := by
  intro m n h
  apply Subgroup.topologicalClosure_mono
  apply Subgroup.closure_mono
  rintro x (hx|⟨x,hx,rfl⟩)
  · exact Or.inl hx
  · refine Or.inr ⟨x^(p^(n-m)), I.pow_mem hx _,?_⟩
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel h]

lemma wild (p : ℕ) : D.W ≤ kernel D p := by
  intro x hx
  apply Subgroup.mem_iInf.mpr
  exact fun n => Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (show x ∈ generators D p n from Or.inl hx))

lemma stage_le (p n : ℕ) : stage D p n ≤ I := by
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le _).mpr
    rintro x (hx|⟨y,hy,rfl⟩)
    · exact D.wild hx
    · exact I.pow_mem hy _
  · rw [← D.tame]
    exact Subgroup.isClosed_topologicalClosure _

lemma le (p : ℕ) : kernel D p ≤ I :=
  (iInf_le (stage D p) 0).trans (stage_le D p 0)

lemma inertia (p : ℕ) :
    I = (Subgroup.closure (insert τ (kernel D p : Set G))).topologicalClosure := by
  have ht : τ ∈ I := D.tame ▸
    (Subgroup.closure _).le_topologicalClosure (Subgroup.subset_closure (Set.mem_insert τ (D.W : Set G)))
  apply le_antisymm
  · exact D.tame.ge.trans (Subgroup.topologicalClosure_mono
      (Subgroup.closure_mono (Set.insert_subset_insert (fun _ h => wild D p h))))
  · apply Subgroup.topologicalClosure_minimal
    · exact (Subgroup.closure_le _).mpr (Set.insert_subset_iff.mpr ⟨ht,le D p⟩)
    · rw [← D.tame]
      exact Subgroup.isClosed_topologicalClosure _

lemma normal (hI : I.Normal) (hW : D.W.Normal) (p : ℕ) : (kernel D p).Normal := by
  have norm (n : ℕ) : (Subgroup.closure (generators D p n)).Normal := by
    constructor
    intro x hx g
    have e : Subgroup.closure (generators D p n) ≤
        (Subgroup.closure (generators D p n)).comap (MulAut.conj g).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      intro y hy
      change g * y * g⁻¹ ∈ Subgroup.closure (generators D p n)
      apply Subgroup.subset_closure
      rcases hy with h|⟨t,ht,rfl⟩
      · exact Or.inl (hW.conj_mem _ h _)
      · exact Or.inr ⟨_,hI.conj_mem t ht g,conj_pow⟩
    exact e hx
  constructor
  intro x hx g
  apply Subgroup.mem_iInf.mpr
  intro n
  let := norm n
  exact (Subgroup.is_normal_topologicalClosure _).conj_mem x
    (Subgroup.mem_iInf.mp hx n) g

theorem dense (u : Unramified I φ) (p : ℕ) :
    (Subgroup.closure (insert φ (insert τ (kernel D p : Set G)))).topologicalClosure = ⊤ := by
  let V := Subgroup.closure (insert φ (insert τ (kernel D p : Set G)))
  have hi : I ≤ V.topologicalClosure := (inertia D p).le.trans
    (Subgroup.topologicalClosure_mono (Subgroup.closure_mono (Set.subset_insert _ _)))
  apply top_unique
  rw [← u.dense]
  apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
  exact (Subgroup.closure_le _).mpr (Set.insert_subset_iff.mpr
    ⟨V.le_topologicalClosure (Subgroup.subset_closure (Set.mem_insert _ _)),hi⟩)

#print axioms normal
#print axioms inertia
#print axioms dense
end NewProof.Selmer.Primary
