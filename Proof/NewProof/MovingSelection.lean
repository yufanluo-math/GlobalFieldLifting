module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.WellFounded

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
The common Frobenius value in the joint proof of Lemmas 5.2 and 5.3.
Here C is the type of admissible one-prime solutions, including a
choice of prime and Frobenius. The diagonal value is chosen once
before prescribing any off-diagonal pattern. In particular this
does not require choosing C for a cyclic pattern in advance.
-/
noncomputable section
namespace NewProof.Moving
open Set
variable {C P U : Type*}

/-- A prescription for an additional solution. Each prime is used at
most once. The auxiliary finite exclusion set is independent of the tests. -/
structure Request (site : C → P) (U : Type*) where
  prev : Finset (C × U)
  apart : Set.InjOn (fun e : C × U => site e.1) ↑prev
  avoid : Finset P

def emptyReq (site : C → P) (U : Type*) : Request site U where
  prev := ∅
  apart := by simp
  avoid := ∅

variable (site : C → P) (cross : C → C → U) (dagger : U → U)

def Fits (r : Request site U) (c : C) : Prop :=
  site c ∉ r.avoid ∧ ∀ e ∈ r.prev, site c ≠ site e.1 ∧
     cross e.1 c = e.2 ∧ cross c e.1 = dagger e.2

def CanExtend : Prop := ∀ r : Request site U, ∃ c, Fits site cross dagger r c

def available (r : Request site U) : Set U :=
  {b | ∃ c, Fits site cross dagger r c ∧ cross c c = b}

def Refines (s r : Request site U) : Prop :=
  ∀ c, Fits site cross dagger s c → Fits site cross dagger r c

/-- Minimality is among all finite prescriptions. Restricting to an
arbitrary extension of a chosen list could lose control of its new entries. -/
theorem constant_diagonal [Finite U] (extend : CanExtend site cross dagger) :
    ∃ (r : Request site U) (b : U), b ∈ available site cross dagger r ∧
      ∀ s : Request site U, Refines site cross dagger s r → b ∈ available site cross dagger s := by
  classical
  let := Fintype.ofFinite U
  let count (r : Request site U) := (available site cross dagger r).toFinset.card
  have existsMin : ∃ n, ∃ r : Request site U, count r = n :=
    ⟨_, emptyReq site U, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec existsMin
  obtain ⟨c, hc⟩ := extend r
  have hb : cross c c ∈ available site cross dagger r := ⟨c,hc,rfl⟩
  refine ⟨r, cross c c, hb, ?_⟩
  intro s hs
  have sub : (available site cross dagger s).toFinset ⊆
      (available site cross dagger r).toFinset := by
    intro b h
    rw [Set.mem_toFinset] at h ⊢
    obtain ⟨d,hd,he⟩ := h
    exact ⟨d,hs d hd,he⟩
  have le : count r ≤ count s := hr ▸ Nat.find_min' existsMin ⟨s,rfl⟩
  have eq := Finset.eq_of_subset_of_card_le sub le
  exact Set.mem_toFinset.mp (eq.symm ▸ Set.mem_toFinset.mpr hb :
    cross c c ∈ (available site cross dagger s).toFinset)

variable {site cross dagger} {J : Type*}

theorem joint_request (r : Request site U) (avoid : Finset P) (s : Finset J) (f : J → C)
    (hf : ∀ i ∈ s, Fits site cross dagger r (f i))
    (inj : Set.InjOn (site ∘ f) ↑s) (x : J → U) :
    ∃ t : Request site U, Refines site cross dagger t r ∧
      ∀ c, Fits site cross dagger t c →
        site c ∉ avoid ∧ ∀ i ∈ s, site c ≠ site (f i) ∧
          cross (f i) c = x i ∧ cross c (f i) = dagger (x i) := by
  classical
  let tag (i : J) := (f i, x i)
  let prev := r.prev ∪ s.image tag
  have hprev : Set.InjOn (fun e : C × U => site e.1) ↑prev := by
    intro u hu v hv heq
    change site u.1 = site v.1 at heq
    rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
    · exact r.apart hu hv heq
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact False.elim (((hf i hi).2 u hu).1 heq.symm)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      exact False.elim (((hf i hi).2 v hv).1 heq)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      exact congrArg tag (inj hi hj heq)
  refine ⟨⟨prev,hprev,r.avoid ∪ avoid⟩,?_,?_⟩
  · intro c h
    exact ⟨fun hc => h.1 (Finset.mem_union_left _ hc),
      fun e he => h.2 e (Finset.mem_union_left _ he)⟩
  · intro c h
    exact ⟨fun hc => h.1 (Finset.mem_union_right _ hc), fun i hi =>
      h.2 (tag i) (Finset.mem_union_right _ (Finset.mem_image_of_mem tag hi))⟩

variable (site cross dagger) [Finite U]

/-- A single diagonal works for every finite Hermitian array off the
diagonal, in particular for the cyclic array depending on that diagonal. -/
theorem select_matrix (extend : CanExtend site cross dagger) :
    ∃ b : U, (∃ c, cross c c = b) ∧
      ∀ (avoid : Finset P) (X : J → J → U),
      (∀ i j, i ≠ j → X i j = dagger (X j i)) →
      ∀ s : Finset J, ∃ f : J → C, Set.InjOn (site ∘ f) ↑s ∧
        (∀ i ∈ s, site (f i) ∉ avoid ∧ cross (f i) (f i) = b) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cross (f i) (f j) = X i j := by
  classical
  obtain ⟨r,b,⟨c,_,hc⟩,min⟩ := constant_diagonal site cross dagger extend
  refine ⟨b, ⟨c,hc⟩, ?_⟩
  intro avoid X sym s
  suffices strong : ∃ f : J → C, Set.InjOn (site ∘ f) ↑s ∧
      (∀ i ∈ s, Fits site cross dagger r (f i)) ∧
      (∀ i ∈ s, site (f i) ∉ avoid ∧ cross (f i) (f i) = b) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cross (f i) (f j) = X i j by
    obtain ⟨f,hi,_,hr,hx⟩ := strong
    exact ⟨f,hi,hr,hx⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => c, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f,hi,hf,hd,hx⟩ := ih
    obtain ⟨t,ht,extra⟩ := joint_request r avoid s f hf hi (fun j => X j a)
    obtain ⟨d,hep,hdd⟩ := min t ht
    obtain ⟨hdn,hcros⟩ := extra d hep
    let g := Function.update f a d
    have ga : g a = d := Function.update_self _ _ _
    have gs (j) (hj : j ∈ s) : g j = f j :=
      Function.update_of_ne (fun h : j = a => ha (h ▸ hj)) _ _
    refine ⟨g,?_,?_,?_,?_⟩
    · intro i hi' j hj' h
      change site (g i) = site (g j) at h
      rcases Finset.mem_insert.mp hi' with ia|ii <;> rcases Finset.mem_insert.mp hj' with ja|jj
      · exact ia.trans ja.symm
      · rw [ia, ga, gs j jj] at h
        exact ((hcros j jj).1 h).elim
      · rw [gs i ii, ja, ga] at h
        exact ((hcros i ii).1 h.symm).elim
      · rw [gs i ii, gs j jj] at h
        exact hi ii jj h
    · intro i hi'
      rcases Finset.mem_insert.mp hi' with rfl|hi'
      · rw [ga]; exact ht d hep
      · rw [gs i hi']; exact hf i hi'
    · intro i hi'
      rcases Finset.mem_insert.mp hi' with rfl|hi'
      · rw [ga]; exact ⟨hdn,hdd⟩
      · rw [gs i hi']; exact hd i hi'
    · intro i hi' j hj' ne
      rcases Finset.mem_insert.mp hi' with hi'|hi' <;> rcases Finset.mem_insert.mp hj' with hj'|hj'
      · exact (ne (hi'.trans hj'.symm)).elim
      · subst i
        rw [ga, gs j hj', sym a j ne]
        exact (hcros j hj').2.2
      · subst j
        rw [gs i hi', ga]
        exact (hcros i hi').2.1
      · rw [gs i hi', gs j hj']
        exact hx i hi' j hj' ne

#print axioms constant_diagonal
#print axioms select_matrix
end NewProof.Moving
end
