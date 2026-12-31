module

public import NewProof.InertiaIncrement
public import NewProof.SplitCupBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Enlarge a compact cycle by unramified reference lifts and then
change their inertia and Frobenius values. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

variable [DecidableEq P] {t : L → B} {q : I → B} {c : G → G → M}
  {b : Locals X t M} {n : Locals X q M} {inv : Invariants X p}
local notation "Old" => (tests X σ ρ χ (places X t))
local notation "Big" => (tests X σ ρ χ (places X (Sum.elim t q)))


omit [TopologicalSpace G] in
theorem more_support : places X t ⊆ places X (Sum.elim t q) := by
  rw [union_places]
  exact subset_union_left

theorem Primitive.enlarge {η : G → Vd} {α : G → G → A}
    (h : Primitive X (places X t) σ ρ χ c η α) (q : I → B) :
    Primitive X (places X (Sum.elim t q)) σ ρ χ c η α where
  lc := h.lc
  support r hr := h.support r (fun e => hr (more_support e))
  eq := h.eq

structure References (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (c : G → G → M) (q : I → B) (n : Locals X q M) : Prop where
  lc : ∀ i, IsLocallyConstant (n i)
  un : ∀ i, UnramLocal X (q i) (n i)
  err : ∀ i, LocalError X σ ρ c (q i) (n i)
  norm : ∀ i, n i 1 = 0


def augment (b : Locals X t M) (n : Locals X q M)
    (a : ∀ i, LocalHom X (q i) M) : Locals X (Sum.elim t q) M
  | Sum.inl j => b j
  | Sum.inr i => fun x => n i x + (a i).val x

omit [DecidableEq P] in
theorem hom_zero {r : B} (a : LocalHom X r M) : a.val 1 = 0 := by
  have e := a.add 1 1
  rw [one_mul] at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem Cone.enlarge (z : Cone X σ ρ t c b) (ref : References X σ ρ c q n)
    (sp : ∀ i, X.Split σ.ker (q i)) (a : ∀ i, LocalHom X (q i) M) :
    Cone X σ ρ (Sum.elim t q) c (augment b n a) where
  lc := z.lc
  support r hr := z.support r (fun e => hr (more_support e))
  dc := z.dc
  local_lc := by
    rintro (j|i)
    · exact z.local_lc j
    · exact lc_pair (ref.lc i) (a i).lc (· + ·)
  db := by
    rintro (j|i)
    · exact z.db j
    change LocalError X σ ρ c (q i) (fun x => n i x + (a i).val x)
    intro x y
    have hx : σ x = 1 := sp i x.property
    have err := ref.err i x y
    simp only [hx,map_one] at err
    change ρ (σ x) (n i y + (a i).val y) - (n i (x*y) + (a i).val (x*y)) +
      (n i x + (a i).val x) = _
    rw [hx,map_one,map_add,(a i).add,← err]
    change n i y + (a i).val y - _ + _ = n i y - _ + _
    abel
  normalized := z.normalized
  local_norm := by
    rintro (j|i)
    · exact z.local_norm j
    · exact (congrArg₂ (· + ·) (ref.norm i) (hom_zero (a i))).trans (add_zero _)

omit [TopologicalSpace G] [DecidableEq P] in
theorem cup_add (r : B) (b d : X.decomp r → M) (η : G → Vd) :
    cup X σ ρ χ r (fun x => b x + d x) η =
      cup X σ ρ χ r b η + cup X σ ρ χ r d η := by
  funext x y
  simp [cup,ev,mul_add]

#print axioms Cone.enlarge
end NewProof.Inertia
end
