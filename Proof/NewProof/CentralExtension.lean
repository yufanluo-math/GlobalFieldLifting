module

public import NewProof.Alternating
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Tactic.Abel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The group U × A with the strictly upper triangular factor set.
This gives the required order and the tame inertia calculation without
assuming a presentation theorem. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {Γ A : Type*} [CommRing A]

@[ext] structure Central (b : Form Γ A) where
  x : Row Γ A
  z : A

namespace Central
variable {b : Form Γ A}

instance : Group (Central b) where
  one := ⟨0,0⟩
  mul u v := ⟨u.x + v.x, u.z + v.z + b u.x v.x⟩
  inv u := ⟨-u.x, -u.z + b u.x u.x⟩
  mul_assoc u v w := by
    apply Central.ext
    · exact add_assoc _ _ _
    · change u.z + v.z + b u.x v.x + w.z + b (u.x+v.x) w.x =
        u.z + (v.z + w.z + b v.x w.x) + b u.x (v.x+w.x)
      rw [map_add,LinearMap.add_apply,map_add]; abel
  one_mul u := by
    apply Central.ext
    · exact zero_add _
    · change 0 + u.z + b 0 u.x = u.z
      rw [map_zero,LinearMap.zero_apply,zero_add,add_zero]
  mul_one u := by
    apply Central.ext
    · exact add_zero _
    · change u.z + 0 + b u.x 0 = u.z
      rw [map_zero,add_zero,add_zero]
  inv_mul_cancel u := by
    apply Central.ext
    · exact neg_add_cancel _
    · change -u.z + b u.x u.x + u.z + b (-u.x) u.x = 0
      rw [map_neg,LinearMap.neg_apply]
      abel

@[simp] theorem x_mul (u v : Central b) : (u*v).x = u.x + v.x := rfl
@[simp] theorem z_mul (u v : Central b) : (u*v).z = u.z + v.z + b u.x v.x := rfl
@[simp] theorem x_one : (1 : Central b).x = 0 := rfl
@[simp] theorem z_one : (1 : Central b).z = 0 := rfl
@[simp] theorem x_inv (u : Central b) : u⁻¹.x = -u.x := rfl

def coords (b : Form Γ A) : Central b ≃ (Row Γ A × A) where
  toFun u := (u.x,u.z)
  invFun v := ⟨v.1,v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite Γ] [Finite A] : Finite (Central b) :=
  Finite.of_injective _ (coords b).injective

theorem card (b : Form Γ A) [Finite Γ] [Finite A] :
    Nat.card (Central b) = Nat.card (Row Γ A) * Nat.card A :=
  (Nat.card_congr (coords b)).trans (Nat.card_prod _ _)

def project (b : Form Γ A) : Central b →* Multiplicative (Row Γ A) where
  toFun u := Multiplicative.ofAdd u.x
  map_one' := rfl
  map_mul' _ _ := rfl

def embed (b : Form Γ A) : Multiplicative A →* Central b where
  toFun t := ⟨0,t.toAdd⟩
  map_one' := rfl
  map_mul' u v := by
    apply Central.ext
    · exact (zero_add _).symm
    · change u.toAdd + v.toAdd = u.toAdd + v.toAdd + b 0 0
      rw [map_zero, add_zero]

theorem exact (b : Form Γ A) : Function.Injective (embed b) ∧
    (embed b).range = (project b).ker ∧ Function.Surjective (project b) := by
  refine ⟨fun _ _ h => congrArg (fun u : Central b => Multiplicative.ofAdd u.z) h, ?_,
    fun v => ⟨⟨v.toAdd,0⟩,rfl⟩⟩
  ext u
  change (∃ t, embed b t = u) ↔ project b u = 1
  constructor
  · rintro ⟨t,rfl⟩; rfl
  · intro h
    exact ⟨Multiplicative.ofAdd u.z,Central.ext (congrArg Multiplicative.toAdd h.symm) rfl⟩

theorem commutes_iff (u v : Central b) :
    u * v = v * u ↔ b u.x v.x - b v.x u.x = 0 := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have e := congrArg Central.z h
    rw [z_mul,z_mul,add_comm v.z u.z] at e
    exact add_left_cancel e
  · intro h
    apply Central.ext
    · exact add_comm _ _
    · rw [z_mul,z_mul,h,add_comm u.z v.z]

theorem central (u : Central b) (t : Multiplicative A) : u * embed b t = embed b t * u := by
  rw [commutes_iff]
  change b u.x 0 - b 0 u.x = 0
  rw [map_zero, map_zero, LinearMap.zero_apply, sub_zero]

theorem pow_coords (u : Central b) (h : b u.x u.x = 0) (r : ℕ) :
    (u ^ r).x = r • u.x ∧ (u ^ r).z = r • u.z := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, x_mul, z_mul, ih.1, ih.2, map_nsmul, LinearMap.smul_apply, h, smul_zero,
      add_zero, succ_nsmul, succ_nsmul]
    exact ⟨rfl,rfl⟩

variable {m : ℕ} [Fintype Γ] [LinearOrder Γ]

/-- Any lift of a basis vector, even after an arbitrary central
translation, has m-th power one. -/
theorem lift_power (f : Form Γ (ZMod m)) (u : Central (upper f)) (i : Γ)
    (h : u.x = atom i) : u ^ m = 1 := by
  have hb : upper f u.x u.x = 0 := by rw [h, upper_diag]
  obtain ⟨hx,hz⟩ := pow_coords u hb m
  exact Central.ext (hx.trans (ZModModule.char_nsmul_eq_zero m _))
    (hz.trans (ZModModule.char_nsmul_eq_zero m _))

theorem tame_forces_commuting (f : Form Γ (ZMod m)) (φ τ : Central (upper f)) (i : Γ)
    (h : τ.x = atom i) (q : ℕ) (hq : ∃ k, q = 1 + m*k)
    (rel : φ * τ = τ ^ q * φ) : φ * τ = τ * φ := by
  obtain ⟨k,rfl⟩ := hq
  rwa [pow_add,pow_one,pow_mul,lift_power f τ i h,one_pow,mul_one] at rel

#print axioms exact
#print axioms central
#print axioms tame_forces_commuting
end Central
end NewProof.Moving
end
