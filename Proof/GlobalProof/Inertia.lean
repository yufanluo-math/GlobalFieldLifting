module

public import GlobalProof.Admissibility
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public section


/-! The roots of unity in §2.1. No perfectness assumption on K is needed. -/
noncomputable section
namespace GlobalProof
open IsLocalRing

variable {K : Type} [Field K] {p : ℕ} {v : FinPrime K}
  {w : ValuationSubring (AlgebraicClosure K)}

theorem residue_nz (hp : p.Prime) (hv : residueChar v ≠ p)
    (hw : w.comap (algebraMap K (AlgebraicClosure K)) = v.val) :
    (p : ResidueField w) ≠ 0 := by
  let i : v.val →+* w := (algebraMap K (AlgebraicClosure K)).comp v.val.subtype |>.codRestrict
    w.toSubring (by
      intro x
      show algebraMap K (AlgebraicClosure K) x.val ∈ w
      rw [← ValuationSubring.mem_comap, hw]
      exact x.property)
  have hu : IsUnit (p : v.val) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    exact fun he => hv (CharP.ringChar_of_prime_eq_zero hp he)
  have hu' := hu.map i
  rw [map_natCast] at hu'
  simpa only [map_natCast] using (residue_ne_zero_iff_isUnit _).mpr hu'

/-- Two roots of unity of order invertible in the residue field are
equal as soon as they have the same reduction. -/
lemma unique_root {A : Type} [CommRing A] [IsLocalRing A] [IsDomain A]
    {m : ℕ} (hm : (m : ResidueField A) ≠ 0) {x y : A}
    (hx : x^m = 1) (hy : y^m = 1) (hxy : residue A x = residue A y) : x = y := by
  have hpos : m ≠ 0 := by
    intro h
    simp [h] at hm
  have hny : residue A y ≠ 0 := by
    intro h
    have ht := congrArg (residue A) hy
    rw [map_pow, h, zero_pow hpos, map_one] at ht
    exact zero_ne_one ht
  have hg : (∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)) ≠ 0 := by
    intro he
    have ht := congrArg (residue A) he
    simp only [map_sum, map_mul, map_pow, hxy, geom_sum₂_self, map_zero] at ht
    exact (mul_ne_zero hm (pow_ne_zero _ hny)) ht
  have he := geom_sum₂_mul x y m
  rw [hx,hy,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg)

/-- Every inertia element at every prolongation acts trivially on
p-power roots of unity away from residue characteristic p. -/
theorem inertia_fixes (hp : p.Prime) (hv : residueChar v ≠ p)
    (hw : w.comap (algebraMap K (AlgebraicClosure K)) = v.val)
    (g : w.decompositionSubgroup K) (hg : g ∈ w.inertiaSubgroup K)
    (a : ℕ) (x : AlgebraicClosure K) (hx : x^(p^a) = 1) :
    g.val x = x := by
  have hm : ((p^a : ℕ) : ResidueField w) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (residue_nz hp hv hw)
  have hxw : x ∈ w := by
    apply (w.valuation_le_one_iff _).mp
    apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ w.valuation x) (pow_ne_zero a hp.ne_zero)).mp
    rw [← map_pow,hx,map_one]
  let y : w := ⟨x,hxw⟩
  have hy : y^(p^a) = 1 := by
    apply w.subtype_injective
    rw [map_pow,map_one]
    exact hx
  have hy' : (g • y)^(p^a) = 1 := by
    rw [← smul_pow',hy,smul_one]
  have hr : residue w (g • y) = residue w y := by
    rw [ResidueField.residue_smul]
    change MulSemiringAction.toRingAut (w.decompositionSubgroup K)
      (ResidueField w) g = 1 at hg
    exact DFunLike.congr_fun hg (residue w y)
  exact congrArg w.subtype (unique_root hm hy' hy hr)

#print axioms residue_nz
#print axioms unique_root
#print axioms inertia_fixes
end GlobalProof
end
