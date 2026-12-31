module

public import NewProof.InertiaAugment
public import NewProof.BlocksRead

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The compact cycles for a fixed splitting action and support form a
linear subspace of the ambient cochains. We do not assume that the
specialized representation is constant in the block parameter. -/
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


variable {e : G → G → M} {b' : Locals X t M}


theorem Cone.zero : Cone X σ ρ t 0 0 where
  lc := IsLocallyConstant.const _
  support _ _ _ _ _ _ := ⟨rfl,rfl⟩
  dc := by intro g h k; simp
  local_lc _ := IsLocallyConstant.const _
  db := by intro j g h; simp
  normalized _ := ⟨rfl,rfl⟩
  local_norm _ := rfl

theorem Cone.add (x : Cone X σ ρ t c b) (y : Cone X σ ρ t e b') :
    Cone X σ ρ t (c+e) (b+b') where
  lc := x.lc.add y.lc
  support r hr u hu g h :=
    ⟨congrArg₂ (· + ·) (x.support r hr u hu g h).1 (y.support r hr u hu g h).1,
     congrArg₂ (· + ·) (x.support r hr u hu g h).2 (y.support r hr u hu g h).2⟩
  dc := by
    intro g h k
    simp only [Pi.add_apply,map_add]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) (x.dc g h k) (y.dc g h k)).trans (add_zero _))
    abel
  local_lc j := (x.local_lc j).add (y.local_lc j)
  db := by
    intro j g h
    simp only [Pi.add_apply,map_add,neg_add]
    rw [← x.db j g h,← y.db j g h]
    abel
  normalized g := by simp [x.normalized,y.normalized]
  local_norm i := by simp [x.local_norm,y.local_norm]

theorem Cone.neg (x : Cone X σ ρ t c b) : Cone X σ ρ t (-c) (-b) where
  lc := x.lc.neg
  support r hr u hu g h :=
    ⟨congrArg Neg.neg (x.support r hr u hu g h).1,congrArg Neg.neg (x.support r hr u hu g h).2⟩
  dc := by
    intro g h k
    simp only [Pi.neg_apply,map_neg]
    refine Eq.trans ?_ ((congrArg Neg.neg (x.dc g h k)).trans neg_zero)
    abel
  local_lc j := (x.local_lc j).neg
  db := by
    intro j g h
    simp only [Pi.neg_apply,map_neg]
    rw [← x.db j g h]
    abel
  normalized g := by simp [x.normalized]
  local_norm i := by simp [x.local_norm]

abbrev Ambient (X : Sites G P B) (t : L → B) (M : Type) :=
  (G → G → M) × Locals X t M

def cycles (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (t : L → B) :
    Submodule A (Ambient X t M) :=
  AddSubgroup.toZModSubmodule p
    { carrier := {w | Cone X σ ρ t w.1 w.2}
      zero_mem' := Cone.zero
      add_mem' := fun {_ _} x y => Cone.add x y
      neg_mem' := fun {_} x => Cone.neg x }

omit [DecidableEq P] in
theorem Primitive.add {η : G → Vd} {α β : G → G → A} (x : Primitive X S σ ρ χ c η α)
    (y : Primitive X S σ ρ χ e η β) : Primitive X S σ ρ χ (c+e) η (α+β) where
  lc := x.lc.add y.lc
  support r hr u hu g h :=
    ⟨congrArg₂ (· + ·) (x.support r hr u hu g h).1 (y.support r hr u hu g h).1,
     congrArg₂ (· + ·) (x.support r hr u hu g h).2 (y.support r hr u hu g h).2⟩
  eq g h k := by
    have a := x.eq g h k
    have b := y.eq g h k
    simp only [ev,Pi.add_apply,map_add,mul_add] at *
    rw [← a,← b]
    abel

#print axioms cycles
#print axioms Primitive.add
end NewProof.Inertia
end
