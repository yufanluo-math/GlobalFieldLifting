module

public import GlobalProof.OCCyclotomicPowerDepth
public import GlobalProof.OCPadicPrincipalUnitClosure

@[expose] public section


/-! A single actual Frobenius coordinate gives the principal-unit
neighborhood in the image of a finite-index kernel. -/

noncomputable section

open scoped Padic

namespace GlobalProof.OC.EventualCyclotomicImage

open CyclotomicPowerDepth PadicPrincipalUnitClosure

variable (p : ℕ) [Fact p.Prime]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (χ : G →* ℤ_[p]ˣ)

/-- A closed finite-index subgroup contains a power of the chosen
Frobenius whose image has positive depth, at least two when `p = 2`.
The closed image then contains the whole principal congruence subgroup. -/
theorem principalKernel_le_image_of_finiteIndex (hχ : Continuous χ) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hindex : H.index ≠ 0) (g : G) (q : ℕ) (hq : 1 < q) (hg : (χ g : ℤ_[p]) = q) :
    ∃ m : ℕ, 0 < m ∧ principalKernel p m ≤ H.map χ := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let C := (ZMod (p ^ 2))ˣ
  obtain ⟨d, hd, -, hdG⟩ := H.exists_pow_mem_of_index_ne_zero hindex g
  let e := d * Nat.card C
  have he : 0 < e := Nat.mul_pos hd Nat.card_pos
  let y := g ^ e
  have hy : y ∈ H := by
    change g ^ (d * Nat.card C) ∈ H
    rw [pow_mul]
    exact H.pow_mem hdG _
  have hres : residueUnits p 2 (χ y) = 1 := by
    change residueUnits p 2 (χ (g ^ (d * Nat.card C))) = 1
    rw [pow_mul, map_pow, map_pow, pow_card_eq_one']
  let u := q ^ e
  have hu : 1 < u := one_lt_pow₀ hq he.ne'
  have huvalue : (χ y : ℤ_[p]) = (u : ℤ_[p]) := by
    change (χ (g ^ e) : ℤ_[p]) = ((q ^ e : ℕ) : ℤ_[p])
    rw [map_pow, Units.val_pow_eq_pow_val, hg, Nat.cast_pow]
  have hud : p ^ 2 ∣ u - 1 := by
    have hz := congrArg Units.val hres
    change PadicInt.toZModPow 2 (χ y : ℤ_[p]) = 1 at hz
    rw [huvalue, map_natCast] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub hu.le, Nat.cast_one, hz, sub_self]
  obtain ⟨c, hm, hm₂, hc, hcoord⟩ :=
    exists_depth_coefficient p u hu ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hud)
      (fun h => by simpa [h] using hud)
  let m := padicValNat p (u - 1)
  have hval : (χ y : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ m * (c : ℤ) := by
    rw [huvalue]
    exact_mod_cast hcoord
  have hcp : ¬ (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hc
  have hclosed : IsClosed (H.map χ : Set ℤ_[p]ˣ) := by
    change IsClosed (χ '' (H : Set G))
    exact (hH.isCompact.image hχ).isClosed
  refine ⟨m, hm, principalKernel_le_closedSubgroup p _ hclosed m hm
    (depth_inequality p hm hm₂) (c : ℤ) hcp (χ y) ⟨y, hy, rfl⟩ hval⟩

/-- For a finite discrete external coordinate, the kernel of that
coordinate has a cyclotomic image containing a principal subgroup. -/
theorem principalKernel_le_image_of_finite_coordinate (hχ : Continuous χ)
    {F : Type*} [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (external : G →* F) (hExternal : Continuous external)
    (g : G) (q : ℕ) (hq : 1 < q) (hg : (χ g : ℤ_[p]) = q) :
    ∃ m : ℕ, 0 < m ∧ principalKernel p m ≤ external.ker.map χ := by
  apply principalKernel_le_image_of_finiteIndex p χ hχ external.ker _ _ g q hq hg
  · exact isClosed_singleton.preimage hExternal
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'

/-- The literal value `1+p^a` gives a member of the actual principal
kernel whenever the exponent is at least `m > 0`. -/
theorem exists_unit_in_principalKernel {m a : ℕ} (hm : 0 < m) (ha : m ≤ a) :
    ∃ u ∈ principalKernel p m, (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a := by
  have aPos : 0 < a := hm.trans_le ha
  have hunit : IsUnit (1 + (p : ℤ_[p]) ^ a) := by
    by_contra nonunit
    have hmax : 1 + (p : ℤ_[p]) ^ a ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr nonunit)
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmax
    simp [zero_pow aPos.ne'] at hmax
  refine ⟨hunit.unit, ?_, hunit.unit_spec⟩
  change residueUnits p m hunit.unit = 1
  apply Units.ext
  change PadicInt.toZModPow m (hunit.unit : ℤ_[p]) = 1
  rw [hunit.unit_spec, map_add, map_one, map_pow, map_natCast, ← Nat.cast_pow]
  have hzero : ((p ^ a : ℕ) : ZMod (p ^ m)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p ha)
  rw [hzero, add_zero]

/-- Every sufficiently deep prescribed principal value has a preimage
whose external finite coordinate is exactly the identity. -/
theorem values_on_finite_coordinate_kernel (hχ : Continuous χ)
    {F : Type*} [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (external : G →* F) (hExternal : Continuous external)
    (g : G) (q : ℕ) (hq : 1 < q) (hg : (χ g : ℤ_[p]) = q) :
    ∃ m : ℕ, IsOpen (external.ker.map χ : Set ℤ_[p]ˣ) ∧
      ∀ a ≥ m, ∃ g' : G, external g' = 1 ∧ (χ g' : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a := by
  obtain ⟨m, hm, hle⟩ := principalKernel_le_image_of_finite_coordinate p χ hχ external hExternal g q hq hg
  refine ⟨m, Subgroup.isOpen_mono hle (isOpen_principalKernel p m), fun a ha => ?_⟩
  obtain ⟨u, hu, hval⟩ := exists_unit_in_principalKernel p hm ha
  obtain ⟨g', hge, rfl⟩ := hle hu
  exact ⟨g', hge, hval⟩

#print axioms principalKernel_le_image_of_finiteIndex
#print axioms principalKernel_le_image_of_finite_coordinate
#print axioms values_on_finite_coordinate_kernel

end GlobalProof.OC.EventualCyclotomicImage
