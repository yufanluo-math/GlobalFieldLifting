module

public import NewProof.SelmerPrimaryCyclic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The p-primary presentation from the usual tame presentation
-/
noncomputable section
namespace NewProof.Selmer.Primary
open Local
set_option maxHeartbeats 180000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Subgroup G} {φ τ : G} {q p : ℕ} (D : Local.Presentation I φ τ q)
variable [CompactSpace G] {E : Type} [Group E]

lemma stage_ker (A : G →* E) (ha : IsLocallyConstant A) (h : kernel D p ≤ A.ker) :
    ∃ n, stage D p n ≤ A.ker := by
  let K : Set G := (A.ker : Set G)ᶜ
  have compact : IsCompact K := (ha.isOpen_fiber 1).isClosed_compl.isCompact
  let T (n : ℕ) := (stage D p n : Set G)
  have empty : K ∩ ⋂ n, T n = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun _ h' =>
      h'.1 (h (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp h'.2)))
  have directed : Directed (· ⊇ ·) T :=
    fun m n => ⟨max m n,fun _ hx => antitone D p (le_max_left m n) hx,
      fun _ hx => antitone D p (le_max_right m n) hx⟩
  obtain ⟨n,hn⟩ := compact.elim_directed_family_closed T
    (fun _ => Subgroup.isClosed_topologicalClosure _) empty directed
  refine ⟨n,fun x hx => ?_⟩
  by_contra h'
  have he : x ∈ K ∩ T n := ⟨h',hx⟩
  rw [hn] at he
  exact he

theorem tame (u : Unramified I φ) (p : ℕ) : PrimaryTame (kernel D p) φ τ p q where
  dense := dense D u p
  relation := wild D p D.relation
  primary := by
    intro E _ _ A ha h
    obtain ⟨n,hn⟩ := stage_ker D A ha h
    have ht : τ ∈ I := D.tame ▸ (Subgroup.closure _).le_topologicalClosure
      (Subgroup.subset_closure (Set.mem_insert τ (D.W : Set G)))
    refine ⟨n,?_⟩
    rw [← map_pow]
    exact hn (Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (show τ ^ (p^n) ∈ generators D p n from Or.inr ⟨τ,ht,rfl⟩)))
  realize := by
    rintro E _ _ F T ⟨n,hn⟩ h
    obtain ⟨A,ha,hw,hφ,hτ⟩ := D.realize F T h
    exact ⟨A,ha,annihilates D A ha hw (hτ.symm ▸ hn),hφ,hτ⟩

#print axioms tame
end NewProof.Selmer.Primary
