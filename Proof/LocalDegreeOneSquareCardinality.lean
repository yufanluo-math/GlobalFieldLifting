module

public import LocalNormRootsFixed
public import GroundTheory.ProfiniteCohomology.RealPlaces.LocalDualityCup
public import GroundTheory.ProfiniteCohomology.LocalTateDuality.TensorHomDualRepRootsOfUnityIsoCartierPairing
public import GroundTheory.ProfiniteCohomology.LocalEulerCharacteristic.EulerCharGaloisOfCardEq

@[expose] public section


/-! The actual local Euler characteristic and Tate pairing supply the
degree-one cardinality for a trivial module at an auxiliary place. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1800000

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in
private theorem card_trivialDegreeZero (A : Rep (ULift.{0} ℤ) Gal(Ω/K)) [IsDiscreteRep A]
    (hA : ∀ g a, A.ρ g a = a) : Nat.card (cohomology A 0) = Nat.card A := by
  let e : A.ρ.invariants ≃ A :=
    ⟨Subtype.val, fun a => ⟨a, fun g => hA g a⟩, fun a => Subtype.ext rfl, fun _ => rfl⟩
  exact Nat.card_congr ((H0Iso A).toLinearEquiv.toEquiv.trans e)

omit [IsSepClosure K Ω] in
/-- The fixed roots of unity suffice for triviality of the actual local Cartier dual. -/
theorem localCartierDual_trivial_of_norm
    (A : Rep (ULift.{0} ℤ) Gal(Ω/K)) {n : ℕ} (hAnn : ∀ a : A, n • a = 0)
    (hA : ∀ g a, A.ρ g a = a) (hnorm : n ∣ Nat.card 𝓀[K] - 1) :
    ∀ g (b : cartierDual K Ω A), (cartierDual K Ω A).ρ g b = b := by
  intro g b
  apply LinearMap.ext
  intro a
  apply Additive.toMul.injective
  apply Units.ext
  let f : A →ₗ[ULift.{0} ℤ] galUnits.{0} K Ω := b
  let z : Ω := (Additive.toMul (f a) : Ωˣ)
  have h : n • (b : A →ₗ[ULift.{0} ℤ] galUnits.{0} K Ω) a = 0 := by
    rw [← map_nsmul, hAnn a, map_zero]
  have hz : z ^ n = 1 :=
    congrArg (fun x : galUnits.{0} K Ω => ((Additive.toMul x : Ωˣ) : Ω)) h
  have hf := coe_cartierDual_ρ_apply A g f a
  have he : g ((Additive.toMul (f (A.ρ g⁻¹ a)) : Ωˣ) : Ω) = g z :=
    congrArg (fun x => g ((Additive.toMul (f x) : Ωˣ) : Ω)) (hA g⁻¹ a)
  exact hf.trans (he.trans (localNorm_roots_fixed (K := K) hnorm g z hz))

/-- Under the auxiliary-place hypotheses the cardinality of H¹ is the
square of the order of its actual coefficient module. -/
theorem localDegreeOne_card_square_of_unitOrder
    (A : Rep (ULift.{0} ℤ) Gal(Ω/K)) [IsDiscreteRep A] [Finite A]
    {n : ℕ} (hn : (n : K) ≠ 0) (hAnn : ∀ a : A, n • a = 0)
    (hunit : IsUnit ((Nat.card A : ℕ) : 𝒪[K]))
    (hA : ∀ g a, A.ρ g a = a) (hnorm : n ∣ Nat.card 𝓀[K] - 1) :
    Nat.card (cohomology A 1) = Nat.card A * Nat.card A := by
  let B := cartierDual K Ω A
  have hcardA : (Nat.card A : K) ≠ 0 := by
    simpa only [map_natCast] using (hunit.map (𝒪[K]).subtype).ne_zero
  let : Finite (cohomology A 1) := finite_cohomology_localField A hcardA 1
  let : Finite (cohomology B 0) := finite_cohomology_cartierDual_localField A hcardA 0
  let : NeZero n := ⟨fun h => hn (h ▸ Nat.cast_zero)⟩
  have hB : ∀ g b, B.ρ g b = b := localCartierDual_trivial_of_norm A hAnn hA hnorm
  obtain ⟨e⟩ := nonempty_addEquiv_galRootsOfUnity (Ksep := Ω) hn
  have hcardB : Nat.card B = Nat.card A :=
    (Nat.card_congr (cartierDualEquivQZ A hAnn e).toEquiv).trans QZ.card_hom
  have h2 : Nat.card (cohomology A 2) = Nat.card A := by
    rw [Nat.card_congr (Equiv.ofBijective _ (bijective_localDualityPairing A hcardA
        (show 2 + 0 = 2 from rfl))), QZ.card_hom, card_trivialDegreeZero B hB, hcardB]
  have hE := card_cohomology_mul_div_eq (Ksep := Ω) A hcardA
  rw [card_quotient_span_eq_one_of_isUnit hunit, Nat.cast_one, inv_one,
    card_trivialDegreeZero A hA, h2] at hE
  have hden : (Nat.card (cohomology A 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := (div_eq_iff hden).mp hE
  rw [one_mul] at h
  exact_mod_cast h.symm

#print axioms localCartierDual_trivial_of_norm
#print axioms localDegreeOne_card_square_of_unitOrder

end LiftingAudit
