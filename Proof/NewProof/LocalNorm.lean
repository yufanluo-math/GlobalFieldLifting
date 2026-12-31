module

public import NewProof.LocalIntertwiner
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Normalizing the tame norm at all primes. In the dyadic case one
Hensel lift of X²+X-b after choosing a sign suffices for every odd norm.
This works in the complete local ring without choosing a 2-adic embedding. -/
noncomputable section
namespace NewProof.Local
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
  {t : (ResidueField R)ˣ →* Rˣ} {q : ℕ}

/-- Data for substitution on every Jordan block, with the same scalar
square root and the same Teichmüller factor for all lengths. -/
def NormChoice (t : (ResidueField R)ˣ →* Rˣ) (q : ℕ) : Prop :=
  ∃ u δ : Rˣ, (u^2 * δ).val = (q:R) ∧ t (reduceUnit R δ) = δ ∧ reduceUnit R u = 1

theorem odd_norm (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : IsUnit (2:R)) (hq : IsUnit (q:R)) : NormChoice t q := by
  let d := t (reduceUnit R hq.unit)
  have hd : reduceUnit R d = reduceUnit R hq.unit := Units.ext (ht _)
  have hu : reduceUnit R (hq.unit/d) = 1 := by rw [map_div,hd,div_self']
  obtain ⟨u,he,hs⟩ := principal_root 2 (by decide) (by simpa using h2)
    (hq.unit/d) (congrArg Units.val hu)
  refine ⟨u,d,?_,congrArg t hd,Units.ext he⟩
  rw [hs,div_mul_cancel,hq.unit_spec]

section Dyadic
variable [CharP (ResidueField R) 2]

omit [HenselianRing R (maximalIdeal R)] in
theorem dyadic_int (b : ℤ) (z : ResidueField R) (hz : z^2+z=1) :
    ∃ a : ResidueField R, a^2+a = (b:ResidueField R) := by
  by_cases hb : b % 2 = 0
  · have he : (b:ResidueField R) = 0 := (CharP.intCast_eq_zero_iff _ 2 _).mpr (by omega)
    exact ⟨0,by rw [he]; ring⟩
  · have he : ((b-1:ℤ):ResidueField R) = 0 :=
      (CharP.intCast_eq_zero_iff _ 2 _).mpr (by omega)
    rw [Int.cast_sub,Int.cast_one,sub_eq_zero] at he
    exact ⟨z,hz.trans he.symm⟩

theorem dyadic_hensel (b : ℤ) (z : ResidueField R) (hz : z^2+z=1) :
    ∃ u : Rˣ, reduceUnit R u = 1 ∧ u.val^2 = 1+4*(b:R) := by
  obtain ⟨r,hr⟩ := dyadic_int b z hz
  obtain ⟨a,ha⟩ := residue_surjective r
  let f : R[X] := X^2 + (X - C (b:R))
  have hmon : f.Monic := by
    apply monic_X_pow_add
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt_iff.mpr ⟨by simp,
      lt_of_le_of_lt degree_C_le (by simp)⟩)
  have hzero : f.eval a ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,ha,← add_sub_assoc,hr]
  have h2 : (2:ResidueField R) = 0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField R) 2
  have hder : IsUnit (residue R (f.derivative.eval a)) := by
    have he : f.derivative.eval a = 2*a+1 := by norm_num [f,Polynomial.derivative_X_pow]
    rw [he,map_add,map_mul,map_ofNat,map_one,h2,zero_mul,zero_add]
    exact isUnit_one
  obtain ⟨x,hx,_⟩ := HenselianRing.is_henselian f hmon a hzero hder
  have h : x^2+x=(b:R) := by apply sub_eq_zero.mp; simpa [Polynomial.IsRoot,f,← add_sub_assoc] using hx
  have hu : residue R (1+2*x) = 1 := by rw [map_add,map_one,map_mul,map_ofNat,h2,zero_mul,add_zero]
  have hv : IsUnit (1+2*x) := (residue_ne_zero_iff_isUnit _).mp (by rw [hu]; exact one_ne_zero)
  refine ⟨hv.unit,Units.ext hu,?_⟩
  rw [hv.unit_spec,← h]; ring

theorem dyadic_norm (t : (ResidueField R)ˣ →* Rˣ) (i : Rˣ) (hi : i.val^2 = -1)
    (z : ResidueField R) (hz : z^2+z=1) (hq : ¬ 2 ∣ q) : NormChoice t q := by
  have h2 : (2:ResidueField R) = 0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField R) 2
  have hir : reduceUnit R i = 1 := by
    apply Units.ext
    change residue R i.val = 1
    have h : (residue R i.val - 1)^2 = 0 := by
      rw [sub_sq,← map_pow,hi,map_neg,map_one,h2]; ring
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  have hm : (q:ℤ)%4 = 1 ∨ (q:ℤ)%4 = 3 := by omega
  rcases hm with h|h
  · obtain ⟨u,hu,he⟩ := dyadic_hensel ((q:ℤ)/4) z hz
    refine ⟨u,1,?_,by rw [map_one,map_one],hu⟩
    rw [mul_one,Units.val_pow_eq_pow_val,he]
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun a : ℤ => (a:R)) (show (1:ℤ)+4*((q:ℤ)/4)=q by omega)
  · obtain ⟨u,hu,he⟩ := dyadic_hensel ((-(q:ℤ)-1)/4) z hz
    refine ⟨i*u,1,?_,by rw [map_one,map_one],by rw [map_mul,hir,hu,mul_one]⟩
    rw [mul_one,Units.val_pow_eq_pow_val,Units.val_mul,mul_pow,hi,he,neg_one_mul]
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat,
      Int.cast_neg] using congrArg (fun a : ℤ => (a:R))
        (show -((1:ℤ)+4*((-(q:ℤ)-1)/4))=q by omega)

end Dyadic
end NewProof.Local
