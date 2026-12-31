module

public import NewProof.Sites
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite removal of temporary primes, with no reintroduction of a removed
prime. A single move acts on the current representation and the current
support. This induction keeps every remaining and previously repaired split
site fixed and composes the conjugations at the original sites. -/
noncomputable section
namespace NewProof.Mixed
open scoped commutatorElement
variable {G P B E J : Type} [Group G] [Group E] [Group J]
variable {X : Sites G P B} {K : Subgroup G} {N : Subgroup E}
variable {ρ₀ ρ ρ' ρ'' : G →* E} {b : B}

/-- Comparison on the full source group, including the character coordinates
if E is an extension group. -/
def Close (N : Subgroup E) (ρ ρ' : G →* E) : Prop :=
  ∀ g, ρ' g * (ρ g)⁻¹ ∈ N

theorem Close.refl (N : Subgroup E) (ρ : G →* E) : Close N ρ ρ := by
  intro g
  rw [mul_inv_cancel]
  exact N.one_mem

theorem Close.trans (h : Close N ρ ρ') (h' : Close N ρ' ρ'') : Close N ρ ρ'' := by
  intro g
  have t := N.mul_mem (h' g) (h g)
  rwa [mul_assoc,inv_mul_cancel_left] at t

theorem conjugate_trans (h : X.ConjugateAt N ρ ρ' b) (h' : X.ConjugateAt N ρ' ρ'' b) :
    X.ConjugateAt N ρ ρ'' b := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,he'⟩ := h'
  refine ⟨l*k,N.mul_mem hl hk,?_⟩
  intro g hg
  rw [he' g hg,he g hg,mul_inv_rev]
  simp only [mul_assoc]

theorem fixed_trans (h : X.FixedAt ρ ρ' b) (h' : X.FixedAt ρ' ρ'' b) :
    X.FixedAt ρ ρ'' b := fun g hg => (h' g hg).trans (h g hg)

theorem fixed_data (h : X.FixedAt ρ ρ' b) {W : B → E → E → Prop}
    (hW : W b (ρ (X.τ b)) (ρ (X.φ b))) : W b (ρ' (X.τ b)) (ρ' (X.φ b)) := by
  rw [h _ (X.ile b (X.τmem b)),h _ (X.φmem b)]
  exact hW

variable [TopologicalSpace G] [DecidableEq P]

/-- The one-prime conclusion needed from the moving lemma. The predicates
on the initial and final Frobenius/inertia data may vary with the frame.
The support s includes all other temporary primes and earlier replacements. -/
def OneRepair (X : Sites G P B) (K : Subgroup G) (N : Subgroup E)
    (S : Finset P) (ρ₀ : G →* E) (temp done : B → E → E → Prop) : Prop :=
  ∀ (s avoid : Finset P) (b : B) (ρ : G →* E),
    S ⊆ s → X.prime b ∉ s → X.Split K b → X.Supported (insert (X.prime b) s) ρ →
    IsLocallyConstant ρ → Close N ρ₀ ρ → temp b (ρ (X.τ b)) (ρ (X.φ b)) →
    ∃ (D : Finset P) (ρ' : G →* E), Disjoint D (insert (X.prime b) s ∪ avoid) ∧
      X.Supported (s ∪ D) ρ' ∧ IsLocallyConstant ρ' ∧ Close N ρ ρ' ∧
      (∀ c, X.prime c ∈ s → X.ConjugateAt N ρ ρ' c ∧ (X.Split K c → X.FixedAt ρ ρ' c)) ∧
      ∀ q ∈ D, ∃ c : B, X.prime c = q ∧ X.Split K c ∧ done c (ρ' (X.τ c)) (ρ' (X.φ c))

variable {S : Finset P} {temp done : B → E → E → Prop}

/-- Eliminate all temporary primes by induction on a finite set of frames.
Fresh replacements avoid the original temporary supports, even after each is
removed from the support of the current representation. -/
theorem remove_temporary (repair : OneRepair X K N S ρ₀ temp done)
    (avoid : Finset P) (U : Finset B) (hinj : Set.InjOn X.prime ↑U)
    (T : Finset P) (hS : S ⊆ T) (ha : ∀ b ∈ U, X.prime b ∈ avoid)
    (hu : ∀ b ∈ U, X.prime b ∉ T)
    (ρ : G →* E) (hsupp : X.Supported (T ∪ U.image X.prime) ρ)
    (hlc : IsLocallyConstant ρ) (hclose : Close N ρ₀ ρ)
    (ht : ∀ b ∈ U, X.Split K b ∧ temp b (ρ (X.τ b)) (ρ (X.φ b))) :
    ∃ (T' : Finset P) (ρ' : G →* E), T ⊆ T' ∧ X.Supported T' ρ' ∧
      IsLocallyConstant ρ' ∧ Close N ρ ρ' ∧
      (∀ c, X.prime c ∈ T → X.ConjugateAt N ρ ρ' c ∧
        (X.Split K c → X.FixedAt ρ ρ' c)) ∧
      ∀ q ∈ T', q ∉ T → q ∉ avoid ∧ ∃ c : B,
        X.prime c = q ∧ X.Split K c ∧ done c (ρ' (X.τ c)) (ρ' (X.φ c)) := by
  classical
  induction U using Finset.induction_on generalizing T ρ with
  | empty =>
    refine ⟨T,ρ,Finset.Subset.refl _,by simpa using hsupp,hlc,Close.refl _ _,?_,?_⟩
    · intro c _
      exact ⟨⟨1,N.one_mem,fun g _ => by simp⟩,fun _ _ _ => rfl⟩
    · intro q hq hne
      exact (hne hq).elim
  | @insert b U hb ih =>
    let s := T ∪ U.image X.prime
    have hTs : T ⊆ s := Finset.subset_union_left
    have hbu : b ∈ insert b U := Finset.mem_insert_self _ _
    have hu' : ∀ x ∈ U, x ∈ insert b U := fun _ hx => Finset.mem_insert_of_mem hx
    have hb' : X.prime b ∉ s := by
      intro h
      rcases Finset.mem_union.mp h with h|h
      · exact hu _ hbu h
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
      exact hb (hinj (hu' _ hx) hbu he ▸ hx)
    have hs' : X.Supported (insert (X.prime b) s) ρ := by
      rw [Finset.image_insert,Finset.union_insert] at hsupp
      exact hsupp
    obtain ⟨D,P',hD,hp,hl,hc,hold,hnew⟩ := repair s avoid b ρ (hS.trans hTs)
      hb' (ht _ hbu).1 hs' hlc hclose (ht _ hbu).2
    have hU : ∀ x ∈ U, X.prime x ∈ s :=
      fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    have huu : ∀ x ∈ U, X.prime x ∉ T ∪ D := by
      intro x hx h
      rcases Finset.mem_union.mp h with h|h
      · exact hu _ (hu' _ hx) h
      exact Finset.disjoint_left.mp hD h
        (Finset.mem_union_right _ (ha _ (hu' _ hx)))
    have hpt : X.Supported ((T ∪ D) ∪ U.image X.prime) P' := by
      rw [Finset.union_right_comm]
      exact hp
    have ht' : ∀ x ∈ U, X.Split K x ∧ temp x (P' (X.τ x)) (P' (X.φ x)) := by
      intro x hx
      obtain ⟨hspl,htmp⟩ := ht x (hu' x hx)
      exact ⟨hspl,fixed_data ((hold x (hU x hx)).2 hspl) htmp⟩
    obtain ⟨T',P'',hsub,hp'',hl'',hc'',hold'',hnew''⟩ := ih
      (fun x hx y hy => hinj (hu' _ hx) (hu' _ hy)) (T ∪ D)
      (hS.trans Finset.subset_union_left) (fun x hx => ha x (hu' x hx))
      huu P' hpt hl (hclose.trans hc) ht'
    refine ⟨T',P'',Finset.subset_union_left.trans hsub,hp'',hl'',hc.trans hc'',?_,?_⟩
    · intro c hcT
      have h₁ := hold c (hTs hcT)
      have h₂ := hold'' c (Finset.mem_union_left _ hcT)
      exact ⟨conjugate_trans h₁.1 h₂.1,fun h => fixed_trans (h₁.2 h) (h₂.2 h)⟩
    · intro q hq hqt
      by_cases hqd : q ∈ D
      · obtain ⟨c,he,hspl,hgood⟩ := hnew q hqd
        have hcm : X.prime c ∈ T ∪ D := he.symm ▸ Finset.mem_union_right _ hqd
        exact ⟨fun h => Finset.disjoint_left.mp hD hqd (Finset.mem_union_right _ h),
          c,he,hspl,fixed_data ((hold'' c hcm).2 hspl) hgood⟩
      · exact hnew'' q hq (by simp [hqt,hqd])

/-- Interface for directly inserting the distinct family of the temporary
prime lemma. The original finite avoidance set may be enlarged arbitrarily. -/
theorem remove_family {A : Type} [Fintype A] (repair : OneRepair X K N S ρ₀ temp done)
    (avoid : Finset P) (f : A → B) (hinj : X.Distinct f) (havoid : X.Avoids f S)
    (hsupp : X.Supported (S ∪ Finset.univ.image (X.prime ∘ f)) ρ₀)
    (hlc : IsLocallyConstant ρ₀)
    (ht : ∀ i, X.Split K (f i) ∧ temp (f i) (ρ₀ (X.τ (f i))) (ρ₀ (X.φ (f i)))) :
    ∃ (S' : Finset P) (ρ' : G →* E), S ⊆ S' ∧ X.Supported S' ρ' ∧
      IsLocallyConstant ρ' ∧ Close N ρ₀ ρ' ∧
      (∀ c, X.prime c ∈ S → X.ConjugateAt N ρ₀ ρ' c ∧
        (X.Split K c → X.FixedAt ρ₀ ρ' c)) ∧
      ∀ q ∈ S', q ∉ S → q ∉ avoid ∪ Finset.univ.image (X.prime ∘ f) ∧ ∃ c : B,
        X.prime c = q ∧ X.Split K c ∧ done c (ρ' (X.τ c)) (ρ' (X.φ c)) := by
  classical
  apply remove_temporary repair _ (Finset.univ.image f) _ S (Finset.Subset.refl _) _ _
    ρ₀ _ hlc (Close.refl _ _)
  · rintro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact ht i
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hinj hxy)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact havoid i
  · rwa [Finset.image_image]

end NewProof.Mixed
