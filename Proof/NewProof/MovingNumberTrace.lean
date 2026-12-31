module

public import NewProof.MovingNumberCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The compact trace of the prescribed tuple

The cup primitive is the zero two-cochain. At the split places
the action is trivial, so the trace reduces to the ordinary
evaluation of the local homomorphism against the dual cocycle.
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
variable {t : J → B} {T : I → B}
  (f : ∀ i, LocalHom X (T i) (Row Γ (ZMod m))) (a : LocalHom X r (Row Γ (ZMod m)))
  [DecidableEq P]
local notation "L" => listBranches t T r
local notation "Y" => (Test X σ χ (places X L))
variable {inv : Invariants X m}
  (sp : ∀ i, X.Split σ.ker (T i)) (sr : X.Split σ.ker r)
  (C : CompactTrace X σ (regular Γ m) χ inv (listBranches t T r))

omit [Fintype I] [Fintype J] [DecidableEq P] in
lemma primitive_zero (η : Test X σ χ S) :
    Inertia.Primitive X S σ (regular Γ m) χ 0 η.val 0 where
  lc := IsLocallyConstant.const _
  support := fun _ _ _ _ _ _ => ⟨rfl,rfl⟩
  eq := by
    intro g h k
    change (χ (σ g) : A)*0 - 0 + 0 - 0 = ev σ (regular Γ m) χ (g*h) (η.val k) 0
    simp [ev]

omit [Fintype I] [Fintype J] [DecidableEq P] [TopologicalSpace G] in
lemma sum_zero (inv : Invariants X m) (r : B) (σ : G →* Γ)
    (χ : Γ →* Aˣ) (η : G → Covectors Γ A) :
    inv r (Inertia.restrict₂ X r 0 + cup X σ (regular Γ m) χ r 0 η) = 0 := by
  have h : Inertia.restrict₂ X r 0 + cup X σ (regular Γ m) χ r 0 η = 0 := by
    funext x y
    simp [Inertia.restrict₂,cup,ev]
  rw [h,map_zero]

theorem trace (η : Y) :
    C.pair 0 _ (cone f a sp sr) η =
      (∑ i, inv (T i) (fun x y => η.val y ((f i).val x))) +
      inv r (fun x y => η.val y (a.val x)) := by
  rw [C.trace _ _ _ η 0 (primitive_zero η),Fintype.sum_sum_type,Fintype.sum_sum_type]
  have old (j : J) : inv (L (.inl j))
      (Inertia.restrict₂ X (L (.inl j)) 0 +
        cup X σ (regular Γ m) χ (L (.inl j)) (locals f a t (.inl j)) η.val) = 0 :=
    sum_zero inv (t j) σ χ η.val
  rw [Finset.sum_eq_zero (fun j _ => old j),zero_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change inv (T i) (0 + cup X σ (regular Γ m) χ (T i) (f i).val η.val) = _
    rw [zero_add,split_cup (sp i)]
  · rw [Fintype.sum_unique]
    change inv r (0 + cup X σ (regular Γ m) χ r a.val η.val) = _
    rw [zero_add,split_cup sr]

#print axioms trace
end NewProof.Moving.Number
