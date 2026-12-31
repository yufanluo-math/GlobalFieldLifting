module

public import Unconditional.GlobalNormPolynomial
public import Unconditional.GlobalNormRoots
public import NewProof.MovingNumberRoots
public import NewProof.CharacterSeparation

@[expose] public section


/-!
# Separation and twists of divisor characters

A subgroup containing (m / gcd(m,deg v)) [v] for every v contains
m times the entire divisor class group. Separate a class outside the
subgroup by a character valued in the m-th roots of unity.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor
open NewProof.Moving NewProof.Moving.Number
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

variable {m : ℕ} [NeZero m] {B : Type} [Field B] {z : B} (hz : IsPrimitiveRoot z m)
  {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem lift_circle {G : Type} [AddCommGroup G] (f : G →+ NewProof.Moving.Circle)
    (tors : ∀ x, m • f x = 0) :
    ∃ g : G →+ ZMod m, ∀ x, residueChar m (g x) = f x := by
  have r (x : G) : ∃ a, residueChar m a = f x := by
    obtain ⟨i,_,hi⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp (tors x)
    refine ⟨((i : ℤ) : ZMod m),?_⟩
    rw [residueChar,ZMod.lift_coe]
    change (((((i : ℤ) : ℚ) / m : ℚ)) : NewProof.Moving.Circle) = f x
    rw [Int.cast_natCast]
    rwa [mul_one] at hi
  choose t ht using r
  exact ⟨{toFun := t
          map_zero' := residueChar_injective m (by rw [ht,map_zero,map_zero])
          map_add' := fun x y => residueChar_injective m (by rw [map_add,ht,ht,ht,map_add])},ht⟩

omit [NeZero m] in
theorem killed_quotient (H : AddSubgroup (Pic k K))
    (h : ∀ v : Place k K, (period m v.deg) • cls (atPrime v) ∈ H) (c : Pic k K) :
    m • c ∈ H := by
  obtain ⟨D,rfl⟩ := QuotientAddGroup.mk'_surjective (principalDivisors k K) c
  change m • cls D ∈ H
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero,smul_zero]; exact H.zero_mem
  | add D E hD hE => rw [map_add,nsmul_add]; exact H.add_mem hD hE
  | single v b =>
    have h1 : m • cls (atPrime v) ∈ H := by
      have hv := H.nsmul_mem (h v) (m.gcd v.deg)
      rw [← mul_smul,mul_comm,period_mul] at hv
      exact hv
    have he : Finsupp.single v b = b • atPrime v := by
      rw [atPrime,Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [he,map_zsmul,smul_comm]
    exact H.zsmul_mem h1 _

include hz in
theorem separating (H : AddSubgroup (Pic k K))
    (h : ∀ v : Place k K, (period m v.deg) • cls (atPrime v) ∈ H)
    (a : Pic k K) (ha : a ∉ H) :
    ∃ χ : Pic k K →+ Additive Bˣ, χ a ≠ 0 ∧
      ∀ v : Place k K, mass χ (atPrime v) ^ period m v.deg = 1 := by
  let q := QuotientAddGroup.mk' H
  have nz : q a ≠ 0 := fun he => ha ((QuotientAddGroup.eq_zero_iff _).mp he)
  obtain ⟨u,hu⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero nz
  let f := (u : (Pic k K ⧸ H) →+ NewProof.Moving.Circle).comp q
  have vanish (x : Pic k K) (hx : x ∈ H) : f x = 0 := by
    have e : q x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
    change u (q x) = 0
    rw [e,map_zero]
  obtain ⟨g,hg⟩ := lift_circle (m := m) f (fun x => by
    rw [← map_nsmul]; exact vanish _ (killed_quotient H h x))
  let χ := (roots hz).comp g
  refine ⟨χ,?_,?_⟩
  · intro he
    have e : g a = 0 := roots_inj hz (he.trans (map_zero _).symm)
    exact hu ((hg a).symm.trans ((congrArg (residueChar m) e).trans (map_zero _)))
  · intro v
    have e : g (period m v.deg • cls (atPrime v)) = 0 :=
      residueChar_injective m (by rw [hg,vanish _ (h v),map_zero])
    have he : χ (period m v.deg • cls (atPrime v)) = 0 := by
      unfold χ
      rw [AddMonoidHom.comp_apply,e,map_zero]
    rw [map_nsmul] at he
    rw [mass,← Units.val_pow_eq_pow_val,← toMul_nsmul,he,toMul_zero,Units.val_one]

variable (χ : Pic k K →+ Additive Bˣ)

def twist (i : ℕ) : Pic k K →+ Additive Bˣ :=
  χ + (zmultiplesHom (Additive Bˣ) (roots hz i)).comp Pic.deg

theorem twist_zero (i : ℕ) (a : Pic k K) (ha : Pic.deg a = 0) :
    twist hz χ i a = χ a := by
  rw [twist,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,ha,map_zero,add_zero]

theorem twist_prime (i : ℕ) (v : Place k K) :
    mass (twist hz χ i) (atPrime v) = mass χ (atPrime v) * (z^v.deg)^i := by
  have e : Pic.deg (cls (atPrime v)) = (v.deg : ℤ) := by
    change deg (atPrime v) = _
    rw [atPrime,deg_single,one_mul]
  rw [mass,twist,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,e,toMul_add,Units.val_mul]
  change _ * (((v.deg : ℤ) • roots hz i).toMul).val = _
  rw [natCast_zsmul,toMul_nsmul,Units.val_pow_eq_pow_val,roots_cast,pow_right_comm]
  rfl

#print axioms separating
#print axioms twist_prime
end GlobalProof.FF.Kummer.Norm
end
