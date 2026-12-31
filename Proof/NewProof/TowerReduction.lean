module

public import NewProof.BootstrapAnchor
public import PrimePowerCyclotomicCube433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The change of cyclotomic level in §§4 and 6. We keep the actual
ramification index, the higher ring's residue identification and the
exact reduction of the chosen lower embedding. -/
noncomputable section
namespace NewProof.Tower
open Matrix NewProof.Graded NewProof.Bootstrap NewProof.Mixed IsLocalRing IsDiscreteValuationRing
variable {p r r₀ h d : ℕ} [Fact p.Prime] {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] {π : R} {π₀ : S}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R

open LiftingAudit NewProof.Trunc

section Degree
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {x : A}

theorem cyclotomic_degree (hx : Irreducible x)
    (hz : IsPrimitiveRoot (1+x) (p^(r+1))) :
    addVal A (p:A) = ↑(p^r*(p-1)) := by
  have he := span_prime_of_primitive_primePower433 p _ _ hz
  rw [add_sub_cancel_left,Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton,
    Nat.totient_prime_pow (Fact.out : p.Prime) (by omega),Nat.add_sub_cancel] at he
  rw [← hx.addVal_pow]
  exact le_antisymm (addVal_le_iff_dvd.mpr he.dvd) (addVal_le_iff_dvd.mpr he.symm.dvd)

theorem parameters (hx : Irreducible x) (hz : IsPrimitiveRoot (1+x) (p^(r+1)))
    (hh : 2 ≤ h) (hr : 2 ≤ r) (le : h ≤ p^r*(p-1)) :
    Nonempty (Parameters A x p (r+1) h) := by
  have hp : 0 < p^(r+1) := pow_pos (Fact.out : p.Prime).pos _
  have hu : IsUnit (1+x) := hz.isUnit hp.ne'
  refine ⟨⟨hh,le.trans ?_,by omega,hx.maximalIdeal_eq,?_,hu.unit,rfl,Units.ext hz.pow_eq_one⟩⟩
  · rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · rw [hx.maximalIdeal_eq,valuation_mem hx,cyclotomic_degree hx hz]
    exact_mod_cast le

end Degree

theorem choose_depth (p : ℕ) [Fact p.Prime] (h n : ℕ) :
    ∃ d : ℕ, h ≤ p^d ∧ 2 ≤ d ∧ n < p^d * (p-1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let d := max h (max (n+1) 2)
  have he : d ≤ p^d := (Nat.lt_two_pow_self (n:=d)).le.trans (Nat.pow_le_pow_left hp _)
  have hu : p^d ≤ p^d*(p-1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨d,(le_max_left _ _).trans he,by dsimp [d]; omega,by dsimp [d] at *; omega⟩

theorem deep_parameter (B : Parameters R π p r h)
    (g : S →+* R) (hd : h ≤ p^d) (e : g π₀ = (1+π)^(p^d)-1)
    (h₀ : maximalIdeal S = Ideal.span {π₀}) :
    maximalIdeal S ≤ RingHom.ker ((proj 𝔪 h).comp g) := by
  have nz : (p:trunc 𝔪 h) = 0 := by
    rw [← map_natCast (proj 𝔪 h)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr B.ram
  let : Nontrivial (trunc 𝔪 h) :=
    (Ideal.Quotient.nontrivial_iff (I:=𝔪^h)).mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self (Nat.ne_of_gt B.pos)))
  let : CharP (trunc 𝔪 h) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr nz
  have hpow : (proj 𝔪 h π) ^ (p^d) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right hd (Ideal.pow_mem_pow B.mem _))
  rw [h₀,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,RingHom.comp_apply,e,
    map_sub,map_pow,map_add,map_one,add_pow_char_pow,hpow,one_pow,add_zero,sub_self]

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem constant (B : Parameters R π p r h)
    (g : S →+* R) (e : ResidueField S ≃+* κ)
    (resg : ∀ x, residue R (g x) = e (residue S x))
    (hk : maximalIdeal S ≤ RingHom.ker ((proj 𝔪 h).comp g)) (x : S) :
    proj 𝔪 h (g x) = B.const (e (residue S x)) := by
  let s : ResidueField S →+* trunc 𝔪 h := Ideal.Quotient.lift _ _ hk
  have eq : s.comp e.symm.toRingHom = B.const := by
    apply (Coefficient.at_height B.pos B.ram).unique _ B.const_res
    intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    change res 𝔪 B.pos (s (e.symm (e v))) = e v
    rw [RingEquiv.symm_apply_apply]
    obtain ⟨u,rfl⟩ := residue_surjective v
    exact resg u
  rw [← eq]
  change proj 𝔪 h (g x) = s (e.symm (e (residue S x)))
  rw [RingEquiv.symm_apply_apply]
  rfl

#print axioms constant
#print axioms cyclotomic_degree
end NewProof.Tower
end
