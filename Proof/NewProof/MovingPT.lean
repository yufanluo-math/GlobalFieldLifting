module

public import NewProof.MovingLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Translating the explicit sum of local invariants into the local
conclusions of the middle exact sequence. In particular the value
on Frobenius at the new prime is left free. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [DecidableEq P] {S : Finset P} [Fintype I]
local notation "A" => ZMod m
local notation "U" => Row Γ A


theorem pt_solve [DecidableEq Γ] (ar : Arithmetic X σ χ p S) (T : I → B) (r : B)
    (ht : X.Distinct T) (ho : X.Avoids T S) (hs : ∀ i, X.Split σ.ker (T i))
    (hr : X.prime r ∉ S ∪ univ.image (X.prime ∘ T)) (split : X.Split σ.ker r)
    (u v : I → U) (hm : ∀ i, m = p ∨ v i = 0)
    (test : ∀ ψ : DualTests X σ χ (S ∪ univ.image (X.prime ∘ T)),
      ψ.val (X.φ r) (atom 1) =
        ∑ i, (ψ.val (X.τ (T i)) (u i) - ψ.val (X.φ (T i)) (v i))) :
    ∃ d : G → U, Crossed σ d ∧ LocallyTrivial X σ S d ∧
      Unram X (insert (X.prime r) (S ∪ univ.image (X.prime ∘ T))) d ∧
      d (X.τ r) = atom 1 ∧
      ∀ i, d (X.φ (T i)) = u i ∧ d (X.τ (T i)) = v i ∧
        ∀ g ∈ X.decomp (T i), ∃ a b : A, d g = a • u i + b • v i := by
  have hrS : X.prime r ∉ S := fun h => hr (mem_union_left _ h)
  let c i := ar.pair.coords (T i) (ho i) (hs i)
  let b := ar.pair.coords r hrS split
  let f i := (c i).localMap (u i) (v i)
  let a : LocalHom X r U := b.localMap 0 (atom 1)
  have orth (ψ : DualTests X σ χ (S ∪ univ.image (X.prime ∘ T))) :
      (∑ i, ar.pair.inv (T i) (f i) ψ.val) + ar.pair.inv r a ψ.val = 0 := by
    have eq (i : I) : ar.pair.inv (T i) (f i) ψ.val =
        ψ.val (X.τ (T i)) (u i) - ψ.val (X.φ (T i)) (v i) := by
      have h : m = p ∨ (f i).val (atInertia X (T i)) = 0 ∨ ψ.val (X.τ (T i)) = 0 := by
        rcases hm i with h | h
        · exact .inl h
        · exact .inr (.inl (by simp [f,h]))
      rw [ar.pair.mixed _ (ho i) (hs i) _ _ ψ.property.1 h]
      simp [f]
    have hτ := ψ.property.2 r hr _ (X.τmem r)
    simp_rw [eq]
    rw [ar.pair.mixed _ hrS split _ _ ψ.property.1 (.inr (.inr hτ))]
    simp [a,test ψ]
  obtain ⟨d,hd,hl,hu,hT,hR⟩ := ar.exact I T r ht ho hs hr split f a orth
  refine ⟨d,hd,hl,hu,(hR (atInertia X r) (X.τmem r)).trans (by simp [a]),?_⟩
  intro i
  refine ⟨(hT i (atFrob X (T i))).trans (by simp [f]),
    (hT i (atInertia X (T i))).trans (by simp [f]),?_⟩
  intro g hg
  exact ⟨(c i).un.val ⟨g,hg⟩, (c i).ra.val ⟨g,hg⟩, hT i ⟨g,hg⟩⟩

#print axioms pt_solve
end NewProof.Moving
end
