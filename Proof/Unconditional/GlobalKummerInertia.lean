module

public import Unconditional.GlobalUnits
public import Unconditional.GlobalKummerRoot
public import GlobalProof.Frob

@[expose] public section


/-!
# Unramified Kummer characters of units

Inertia fixes every p-th root of a unit at a prime of residue
characteristic different from p. We work directly in a prolongation,
without choosing a completion.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open GroundTheory.FunctionField IsLocalRing
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

theorem unique_unit_root {A : Type} [CommRing A] [IsLocalRing A] [IsDomain A]
    {m : ℕ} (hm : (m : ResidueField A) ≠ 0) {x y : A} (hy : IsUnit y)
    (he : x^m = y^m) (hr : residue A x = residue A y) : x = y := by
  have hg : (∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)) ≠ 0 := by
    intro h
    have e := congrArg (residue A) h
    simp only [map_sum,map_mul,map_pow,hr,geom_sum₂_self,map_zero] at e
    exact (mul_ne_zero hm (pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr hy))) e
  have h := geom_sum₂_mul x y m
  rw [he,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure K

theorem in_prolongation (a : Point K) {y : Ω} {x : K} (h : x ∈ a.v.val)
    (he : y ^ p = algebraMap K Ω x) : y ∈ a.w := by
  apply (a.w.valuation_le_one_iff _).mp
  apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ a.w.valuation y)
    (Fact.out : p.Prime).ne_zero).mp
  rw [← map_pow,he,a.w.valuation_le_one_iff,← ValuationSubring.mem_comap,a.liesOver]
  exact h

theorem fixed_root (c : Cross K p) (a : Point K) {x : Kˣ}
    (hx : x.val ∈ a.v.val) (hi : x.val⁻¹ ∈ a.v.val)
    (g : D a) (hg : g ∈ I a) {y : Ω} (he : y^p = algebraMap K Ω x.val) : g.val y = y := by
  let b : a.w := ⟨y,in_prolongation a hx he⟩
  have hu : IsUnit b := by
    let d : a.w := ⟨y⁻¹,in_prolongation (p := p) a hi (by rw [inv_pow,he,map_inv₀])⟩
    exact IsUnit.of_mul_eq_one d
      (Subtype.ext (mul_inv_cancel₀ (nonzero (Fact.out : p.Prime).pos he)))
  have pow : (g • b)^p = b^p := by
    apply a.w.subtype_injective
    rw [map_pow,map_pow]
    change (g.val y)^p = y^p
    rw [← map_pow,he,AlgEquiv.commutes]
  have hr : residue a.w (g • b) = residue a.w b := by
    rw [ResidueField.residue_smul]
    change MulSemiringAction.toRingAut (D a) (ResidueField a.w) g = 1 at hg
    exact DFunLike.congr_fun hg (residue a.w b)
  exact congrArg a.w.subtype
    (unique_unit_root (residue_nz (Fact.out : p.Prime) (away c a.v) a.liesOver) hu pow hr)

variable (k : Type) [Field k] [Finite k] [Algebra k K] [IsFunctionField k K]
  {ζ : K} (hz : IsPrimitiveRoot ζ p)

theorem unramified (c : Cross K p) {T : Finset (FinPrime K)} {x : Kˣ} (hx : Supported k T x)
    (a : Point K) (hv : a.v ∉ T) (g : D a) (hg : g ∈ I a) :
    character hz x g.val = 0 := by
  have h : (intrinsicPrime k a.v).ord x.val = 0 := hx a.v hv
  have h1 : x.val ∈ a.v.val :=
    ((intrinsicPrime k a.v).ord_nonneg_iff x.ne_zero).mp h.ge
  have h2 : x.val⁻¹ ∈ a.v.val := by
    apply ((intrinsicPrime k a.v).ord_nonneg_iff (inv_ne_zero x.ne_zero)).mp
    rw [Place.ord_inv,h,neg_zero]
  obtain ⟨y,he⟩ := root_exists (p := p) (E := Ω) x
  exact (character_eq_zero_iff hz x _ he).mpr (fixed_root c a h1 h2 g hg he)

#print axioms unramified
end GlobalProof.FF.Kummer
end
