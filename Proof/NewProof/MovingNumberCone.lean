module

public import NewProof.MovingNumberRegular

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The cone with prescribed local classes and zero global two-cocycle
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia Finset
set_option maxRecDepth 7700
set_option maxHeartbeats 280000
variable {G P B Γ I J : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  {S S' : Finset P} {r : B} [Fintype I] [Fintype J]
local notation "A" => ZMod m
local notation "U" => Row Γ A

def listBranches (t : J → B) (T : I → B) (r : B) : J ⊕ I ⊕ Unit → B :=
  Sum.elim t (Sum.elim T fun _ => r)
variable {t : J → B} {T : I → B}
  (f : ∀ i, LocalHom X (T i) (Row Γ (ZMod m))) (a : LocalHom X r (Row Γ (ZMod m)))
  [DecidableEq P]
local notation "L" => listBranches t T r
local notation "Y" => (Test X σ χ (places X L))

omit [TopologicalSpace G] in
lemma list_places :
    places X L = insert (X.prime r) (places X t ∪ places X T) := by
  rw [listBranches,union_places,union_places]
  simp only [show places X (fun _ : Unit => r) = {X.prime r} by
    ext x
    simp [places]]
  ext x
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

omit [TopologicalSpace G] in
lemma distinct_list (dt : X.Distinct t) (dT : X.Distinct T) (out : X.Avoids T (places X t))
    (hr : X.prime r ∉ places X t ∪ places X T) : X.Distinct L := by
  have ht : X.prime r ∉ places X t := fun h => hr (mem_union_left _ h)
  have hT : X.prime r ∉ places X T := fun h => hr (mem_union_right _ h)
  apply distinct_union dt (distinct_union dT
    (show X.Distinct (fun _ : Unit => r) from fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => hT))
  rintro (i|i)
  · exact out i
  · exact ht

def locals (f : ∀ i, LocalHom X (T i) U) (a : LocalHom X r U) (t : J → B) : Locals X (listBranches t T r) U
  | .inl _ => fun _ => 0
  | .inr (.inl i) => (f i).val
  | .inr (.inr _) => a.val

omit [Fintype I] [Fintype J] [DecidableEq P] in
lemma hom_zero {M : Type} [AddCommGroup M] (u : LocalHom X r M) : u.val 1 = 0 := by
  have h := u.add 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem cone (sp : ∀ i, X.Split σ.ker (T i)) (sr : X.Split σ.ker r) :
    Cone X σ (regular Γ m) L 0 (locals f a t) where
  lc := IsLocallyConstant.const _
  support := fun _ _ _ _ _ _ => ⟨rfl,rfl⟩
  dc := by
    intro g h k
    change regular Γ m (σ g) 0 - 0 + 0 - 0 = 0
    rw [map_zero,sub_zero,add_zero,sub_zero]
  local_lc := by
    rintro (j|i|_)
    · exact IsLocallyConstant.const (X := X.decomp (t j)) (0:U)
    · exact (f i).lc
    · exact a.lc
  db := by
    rintro (j|i|j) g h
    · change regular Γ m (σ g) 0 - 0 + 0 = -(0:U)
      rw [map_zero,sub_zero,add_zero,neg_zero]
    · change regular Γ m (σ g) ((f i).val h) - (f i).val (g*h) + (f i).val g = -(0:U)
      rw [show σ g = 1 from sp i g.property,map_one]
      change (f i).val h - (f i).val (g*h) + _ = _
      erw [(f i).add g h]
      abel
    · change regular Γ m (σ g) (a.val h) - a.val (g*h) + a.val g = -(0:U)
      rw [show σ g = 1 from sr g.property,map_one]
      change a.val h - a.val (g*h) + _ = _
      erw [a.add g h]
      abel
  normalized := fun _ => ⟨rfl,rfl⟩
  local_norm := by
    rintro (_|i|_)
    · rfl
    · exact hom_zero (f i)
    · exact hom_zero a

#print axioms cone
end NewProof.Moving.Number
