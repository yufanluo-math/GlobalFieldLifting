module

public import NewProof.MovingModule

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Twisting a representation by an additive kernel. The image condition,
conjugation action and p-exponent are all explicit. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [DecidableEq P] {S : Finset P} [Fintype I]
local notation "A" => ZMod m
local notation "U" => Row Γ A

variable {O : Type} [Fintype O] {F : G →* E} 
  {Q : O → B} {φ Δ : G}
variable {M : Type} [AddCommGroup M] [Module (ZMod m) M] 
  {ρ : Γ →* (M ≃ₗ[ZMod m] M)}

variable {N : Subgroup E} {D : G →* E} {z : G → M}

structure Kernel (M : Type) [AddCommGroup M] (N : Subgroup E) where
  inc : M → E
  add : ∀ v w, inc (v+w) = inc v * inc w
  mem : ∀ v, inc v ∈ N
  onto : ∀ x ∈ N, ∃ v, inc v = x
  inj : Function.Injective inc

namespace Kernel
variable (ι : Kernel M N)

theorem zero : ι.inc 0 = 1 := by
  have h := ι.add 0 0
  rw [zero_add] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem neg (v : M) : ι.inc (-v) = (ι.inc v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ι.add,neg_add_cancel,ι.zero]

theorem nsmul (a : ℕ) (v : M) : ι.inc (a • v) = ι.inc v ^ a := by
  induction a with
  | zero => rw [zero_smul,pow_zero,ι.zero]
  | succ a ih => rw [succ_nsmul,ι.add,ih,pow_succ]

include ι in
theorem exponent {x : E} (h : x ∈ N) : x ^ m = 1 := by
  obtain ⟨v,rfl⟩ := ι.onto _ h
  rw [← ι.nsmul,← Nat.cast_smul_eq_nsmul A,ZMod.natCast_self,zero_smul,ι.zero]

def Acts (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (D : G →* E) : Prop :=
  ∀ g v, ι.inc (ρ (σ g) v) = D g * ι.inc v * (D g)⁻¹

variable {ι} (act : ι.Acts σ ρ D) (hz : Cocycle σ ρ z)

def twist (act : ι.Acts σ ρ D) (hz : Cocycle σ ρ z) : G →* E where
  toFun g := ι.inc (z g) * D g
  map_one' := by
    have h := hz.add 1 1
    simp only [one_mul,map_one] at h
    have e : z 1 = 0 := add_left_cancel ((add_zero _).trans h).symm
    rw [e,ι.zero,map_one,one_mul]
  map_mul' g h := by
    rw [hz.add,ι.add,act,map_mul]
    simp [mul_assoc]

omit [DecidableEq P] in
theorem continuous (hc : IsLocallyConstant (D : G → E)) :
    IsLocallyConstant (twist act hz : G → E) := lc_pair hz.lc hc (fun v x => ι.inc v * x)

omit [DecidableEq P] in
theorem diff (g : G) : twist act hz g * (D g)⁻¹ ∈ N := by
  change ι.inc (z g) * D g * _ ∈ N
  rw [mul_inv_cancel_right]
  exact ι.mem _

omit [DecidableEq P] in
theorem local_conj {r : B} (h : CoboundaryAt X σ ρ z r) :
    X.ConjugateAt N D (twist act hz) r := by
  obtain ⟨a,ha⟩ := h
  refine ⟨ι.inc (-a),ι.mem _,?_⟩
  intro g hg
  change ι.inc (z g) * D g = _
  rw [ha _ hg,sub_eq_add_neg,add_comm,ι.add,act,ι.neg,inv_inv]
  simp [mul_assoc]

omit [DecidableEq P] in
theorem fixed {r : B} (h : CoboundaryAt X σ ρ z r) (sp : X.Split σ.ker r) :
    X.FixedAt D (twist act hz) r := by
  intro g hg
  change ι.inc (z g) * D g = _
  rw [h.trivial g hg (sp hg),ι.zero,one_mul]

omit [DecidableEq P] in
theorem equal_of_zero {g : G} (e : z g = 0) : twist act hz g = D g := by
  change ι.inc (z g) * D g = _
  rw [e,ι.zero,one_mul]

#print axioms twist
#print axioms local_conj
end Kernel
end NewProof.Moving
end
