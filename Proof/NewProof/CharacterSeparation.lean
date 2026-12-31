module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The annihilator test in §5 with arbitrary exponent m. In particular
this does not invoke vector space duality when m is a proper prime power. -/
noncomputable section
namespace NewProof.Moving
abbrev Circle := AddCircle (1 : ℚ)

variable (m : ℕ) [NeZero m]

def rationalChar : ℤ →+ Circle where
  toFun k := ((k : ℚ) / m : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [add_div]

theorem rationalChar_kills : rationalChar m m = 0 := by
  have nz : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  change (((((m : ℤ) : ℚ) / m : ℚ)) : Circle) = 0
  rw [Int.cast_natCast, div_self nz]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨1, one_smul _ _⟩

def residueChar : ZMod m →+ Circle :=
  ZMod.lift m ⟨rationalChar m, rationalChar_kills m⟩

theorem residueChar_injective : Function.Injective (residueChar m) := by
  apply (ZMod.lift_injective m).mpr
  intro a ha
  change (((a : ℚ) / m : ℚ) : Circle) = 0 at ha
  obtain ⟨b,hb⟩ := (AddCircle.coe_eq_zero_iff _).mp ha
  rw [zsmul_eq_mul, mul_one, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne m))] at hb
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨b, by rw [mul_comm]; exact_mod_cast hb.symm⟩

variable {M : Type*} [AddCommGroup M] [Module (ZMod m) M]

theorem residueChar_range (f : M →+ Circle) (x : M) : ∃ a, residueChar m a = f x := by
  have h : m • f x = 0 := by rw [← map_nsmul, ZModModule.char_nsmul_eq_zero m, map_zero]
  obtain ⟨k,_,hk⟩ := (AddCircle.nsmul_eq_zero_iff (Nat.pos_of_ne_zero (NeZero.ne m))).mp h
  refine ⟨((k : ℤ) : ZMod m), ?_⟩
  rw [residueChar, ZMod.lift_coe]
  change (((((k : ℤ) : ℚ) / m : ℚ)) : Circle) = f x
  rw [Int.cast_natCast]
  rwa [mul_one] at hk

/-- Every additive character on a Z/m-module factors uniquely through
the standard embedding of Z/m in Q/Z. -/
theorem character_lift (f : M →+ Circle) :
    ∃ ℓ : M →ₗ[ZMod m] ZMod m, ∀ x, residueChar m (ℓ x) = f x := by
  choose t ht using residueChar_range m f
  let g : M →+ ZMod m :=
    { toFun := t
      map_zero' := residueChar_injective m (by rw [ht, map_zero, map_zero])
      map_add' := fun x y => residueChar_injective m (by rw [map_add, ht, ht, ht, map_add]) }
  refine ⟨{g with map_smul' := ?_}, ht⟩
  intro a x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
  change g ((b : ZMod m) • x) = (b : ZMod m) • g x
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

/-- The double annihilator property over the possibly nonreduced ring
Z/m. We construct the separating functional through the actual quotient. -/
theorem mem_of_annihilator (W : Submodule (ZMod m) M) (x : M)
    (h : ∀ ℓ : M →ₗ[ZMod m] ZMod m, (∀ w ∈ W, ℓ w = 0) → ℓ x = 0) : x ∈ W := by
  by_contra hn
  have ne : W.mkQ x ≠ 0 := fun hx => hn ((Submodule.Quotient.mk_eq_zero _).mp hx)
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ne
  obtain ⟨g,hg⟩ := character_lift m (χ : (M ⧸ W) →+ Circle)
  have vanish := h (g.comp W.mkQ) (fun w hw => by
    rw [LinearMap.comp_apply, show W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw,
      map_zero])
  exact hχ ((hg (W.mkQ x)).symm.trans ((congrArg (residueChar m) vanish).trans (map_zero _)))

/-- A cohomological obstruction need only be tested against functionals
killing the norm image and the identity basis vector. -/
theorem norm_decomposition (τ : M →ₗ[ZMod m] M) (e B : M)
    (h : ∀ ℓ : M →ₗ[ZMod m] ZMod m, ℓ e = 0 →
      (∀ x, ℓ (x + τ x) = 0) → ℓ B = 0) :
    ∃ C : M, ∃ b : ZMod m, B = C + τ C + b • e := by
  let N : M →ₗ[ZMod m] M := LinearMap.id + τ
  have mem : B ∈ N.range ⊔ Submodule.span (ZMod m) {e} := by
    apply mem_of_annihilator m
    intro ℓ hz
    apply h ℓ
    · exact hz e (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · intro x
      exact hz _ (Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨x,rfl⟩))
  obtain ⟨_, ⟨C,rfl⟩, z, hz, hB⟩ := Submodule.mem_sup.mp mem
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨C,b,hB.symm⟩

#print axioms character_lift
#print axioms mem_of_annihilator
#print axioms norm_decomposition
end NewProof.Moving
end
