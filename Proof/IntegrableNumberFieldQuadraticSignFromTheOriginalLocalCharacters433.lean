module

public import GroundTheory.GlobalFields.Adele.WeakApproxUnits
public import GroundTheory.GlobalFields.KummerTheory.LocalIndexAtPlace
public import GroundTheory.ProfiniteCohomology.GaloisModules.Discrete
public import GroundTheory.ProfiniteCohomology.DiscreteModules.IsDiscreteRepIffForallExistsOpenNormalSubgroup
public import GroundTheory.ProfiniteCohomology.RestrictedRamification.LocalMaps
public import QuadraticCharacterKummer

@[expose] public section


noncomputable section
namespace LiftingAudit.NumberField
open _root_.NumberField IsDedekindDomain GroundTheory.Global

private theorem realCompletionUnitSquaresOpen {K : Type} [Field K] [NumberField K]
    (w : InfinitePlace K) (hw : w.IsReal) :
    IsOpen ((powMonoidHom 2 : w.Completionˣ →* w.Completionˣ).range : Set w.Completionˣ) := by
  let e := Units.mapEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toMulEquiv
  have he (u : w.Completionˣ) :
      u ∈ (powMonoidHom 2 : w.Completionˣ →* w.Completionˣ).range ↔
        e u ∈ (powMonoidHom 2 : ℝˣ →* ℝˣ).range := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, (map_pow e y 2).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, e.injective ?_⟩
      simpa only [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply] using hy
  have eqSet : ((powMonoidHom 2 : w.Completionˣ →* w.Completionˣ).range : Set w.Completionˣ) =
      (fun u : w.Completionˣ => InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (u : w.Completion)) ⁻¹' Set.Ioi 0 := by
    ext u
    rw [SetLike.mem_coe, he, mem_range_powMonoidHom_real_iff_of_even (by decide) (by decide)]
    change 0 < InfinitePlace.Completion.ringEquivRealOfIsReal hw (u : w.Completion) ↔ _
    rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
    rfl
  rw [eqSet]
  exact isOpen_Ioi.preimage ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.comp
    Units.continuous_val)

/-- Weak approximation in the actual finite and real completions of one number field.
The nonzero representative is a single global unit of the field, with no restriction on dyadic ramification. -/
theorem actualLocalSquareClassesHaveOneNumberFieldRepresentative433
    {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset (InfinitePlace K))
    (realPlaces : ∀ w : T, w.1.IsReal)
    (b : (v : S) → (v.1.adicCompletion K)ˣ) (c : (w : T) → w.1.Completionˣ) :
    ∃ a : Kˣ,
      (∀ v : S, ∃ unit : (v.1.adicCompletion K)ˣ,
        unit ^ 2 = Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom a * (b v)⁻¹) ∧
      (∀ w : T, ∃ unit : w.1.Completionˣ,
        unit ^ 2 = Units.map (algebraMap K w.1.Completion).toMonoidHom a * (c w)⁻¹) := by
  classical
  let U : Set (((v : S) → (v.1.adicCompletion K)ˣ) × ((w : T) → w.1.Completionˣ)) :=
    {p | (∀ v : S, p.1 v * (b v)⁻¹ ∈ (powMonoidHom 2).range) ∧
      ∀ w : T, p.2 w * (c w)⁻¹ ∈ (powMonoidHom 2).range}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun v : S ↦
      (isOpen_range_powMonoidHom_adicCompletion v.1 (by decide : 2 ≠ 0)).preimage
        (((continuous_apply v).comp continuous_fst).mul continuous_const)).inter
      (isOpen_iInter_of_finite fun w : T ↦ (realCompletionUnitSquaresOpen w.1 (realPlaces w)).preimage
        (((continuous_apply w).comp continuous_snd).mul continuous_const))
  have hne : U.Nonempty := by
    refine ⟨(b,c), fun v => ?_, fun w => ?_⟩
    · change b v * (b v)⁻¹ ∈ _
      rw [mul_inv_cancel]
      exact one_mem _
    · change c w * (c w)⁻¹ ∈ _
      rw [mul_inv_cancel]
      exact one_mem _
  obtain ⟨a, ha⟩ := (denseRange_units_prod_pi S T).exists_mem_open hU hne
  exact ⟨a, ha⟩

#print axioms actualLocalSquareClassesHaveOneNumberFieldRepresentative433
end LiftingAudit.NumberField

noncomputable section
namespace LiftingAudit.NumberField

private def integerSignParity : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := by decide
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- Recover a local nonzero square-class representative directly from an integral sign character. -/
theorem localIntegerSignHasAnActualQuadraticRadical433
    {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
    (χ : Gal(L/F) →* ℤˣ) (hχ : IsLocallyConstant χ) :
    ∃ (b : Fˣ) (y : L), y ≠ 0 ∧ y^2 = algebraMap F L (b : F) ∧
      ∀ g, g y = ((χ g : ℤ) : L) * y := by
  let ψ := integerSignParity.comp χ
  have hψ : IsLocallyConstant ψ := hχ.comp integerSignParity
  obtain ⟨a,y,yn,ya,act⟩ := LiftingAudit.exists_kummer_square_for_quadratic_character ψ hψ
  have an : a ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 yn) (ya.trans (map_zero _))
  refine ⟨Units.mk0 a an, y, yn, ya, fun g => ?_⟩
  have h := act g
  change g y = (-1:L)^((integerSignParity (χ g)).toAdd.val) * y at h
  rcases Int.units_eq_one_or (χ g) with e | e
  · rw [e] at h ⊢
    simpa only [show (integerSignParity 1).toAdd.val = 0 by decide, pow_zero, one_mul,
      Units.val_one, Int.cast_one] using h
  · rw [e] at h ⊢
    simpa only [show (integerSignParity (-1)).toAdd.val = 1 by decide, pow_one,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] using h

#print axioms localIntegerSignHasAnActualQuadraticRadical433
end LiftingAudit.NumberField

noncomputable section
namespace LiftingAudit.NumberField
open GroundTheory.ProfCoh
attribute [local instance 2000] Rep.hV2

variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
variable (a : K) (x : Ω) (hx : x ≠ 0) (sq : x ^ 2 = algebraMap K Ω a)

private def signValue (g : Gal(Ω/K)) (x : Ω) : ℤˣ :=
  by classical exact if g x = x then 1 else -1

omit [CharZero Ω] in
private theorem signAction (a : K) (x : Ω) (hsq : x ^ 2 = algebraMap K Ω a) (g : Gal(Ω/K)) :
    g x = (((signValue g x : ℤ) : Ω)) * x := by
  classical
  have squares : (g x)^2 = x^2 := by
    calc
      (g x)^2 = g (x^2) := (map_pow g x 2).symm
      _ = algebraMap K Ω a := by rw [hsq, AlgEquiv.commutes]
      _ = x^2 := hsq.symm
  by_cases h : g x = x
  · rw [show signValue g x = 1 from if_pos h]
    simpa using h
  · rw [show signValue g x = -1 from if_neg h]
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp squares).resolve_left h

/-- The character is defined on the specified absolute closure by its action on the chosen root. -/
def actualQuadraticRootSign (a : K) (x : Ω) (hx : x ≠ 0) (sq : x^2 = algebraMap K Ω a) :
    Gal(Ω/K) →* ℤˣ where
  toFun g := signValue g x
  map_one' := by
    classical
    exact if_pos rfl
  map_mul' g h := by
    have ht := signAction a x sq (g*h)
    have hu : (g*h) x = ((signValue g x : ℤ) : Ω) * ((signValue h x : ℤ) : Ω) * x := by
      change g (h x) = _
      rw [signAction a x sq h, map_mul, map_intCast, signAction a x sq g]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
    have eq := mul_right_cancel₀ hx (ht.symm.trans hu)
    apply Units.ext
    change (signValue (g*h) x : ℤ) = (signValue g x : ℤ) * (signValue h x : ℤ)
    exact_mod_cast eq

theorem actualQuadraticRootSign_action (g : Gal(Ω/K)) :
    g x = (((actualQuadraticRootSign a x hx sq g : ℤ) : Ω)) * x :=
  signAction a x sq g

theorem actualQuadraticRootSign_locallyConstant [IsGalois K Ω] :
    IsLocallyConstant (actualQuadraticRootSign a x hx sq) := by
  have ev : IsLocallyConstant (fun g : Gal(Ω/K) => g x) :=
    isLocallyConstant_apply (galAddInt.{0} K Ω) x
  classical
  exact ev.comp (fun y : Ω => if y = x then (1 : ℤˣ) else -1)

section Local
variable {F L : Type} [Field F] [Field L] [CharZero L] [Algebra K F] [Algebra F L] [Algebra K L]
    [IsScalarTower K F L] [Normal K Ω]

/-- If the same square class represents the specified local character, restriction along the
chosen embedding agrees pointwise. No compatibility of the two chosen square roots is assumed. -/
theorem actualQuadraticRootSign_restrict_of_squareClass
    (ι : Ω →ₐ[K] L) (χ : Gal(L/F) →* ℤˣ)
    {b c : F} (hc2 : algebraMap K F a = c ^ 2 * b)
    (y : L) (hy2 : y ^ 2 = algebraMap F L b)
    (hyχ : ∀ g : Gal(L/F), g y = ((χ g : ℤ) : L) * y) :
    (actualQuadraticRootSign a x hx sq).comp (decompHom F ι) = χ := by
  classical
  let C := algebraMap F L c
  have hroot : (ι x) ^ 2 = (C * y) ^ 2 := by
    rw [← map_pow, sq, ι.commutes, IsScalarTower.algebraMap_apply K F L, hc2,
      map_mul, map_pow, mul_pow, hy2]
  have hlocal (g : Gal(L/F)) :
      g (ι x) = ((χ g : ℤ) : L) * ι x := by
    have act : g (C * y) = ((χ g : ℤ) : L) * (C * y) := by
      rw [map_mul, show g C = C from g.commutes c, hyχ]
      ac_rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot with h | h
    · simpa only [h] using act
    · rw [h, map_neg, act, mul_neg]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  have globalAct := congrArg ι (signAction a x sq ((decompHom F ι) g))
  have eq : (((signValue ((decompHom F ι) g) x : ℤ) : L)) = ((χ g : ℤ) : L) := by
    apply mul_right_cancel₀ ((map_ne_zero ι).2 hx)
    rw [map_mul, map_intCast, decompHom_apply] at globalAct
    exact globalAct.symm.trans (hlocal g)
  exact_mod_cast eq

end Local
#print axioms actualQuadraticRootSign
#print axioms actualQuadraticRootSign_locallyConstant
#print axioms actualQuadraticRootSign_restrict_of_squareClass
end LiftingAudit.NumberField

noncomputable section
namespace LiftingAudit.NumberField
open _root_.NumberField

/-- Real determinant parity is specified by the integer b alone. The archimedean local
character and its local constancy are constructed, together with a square root of -1.
Every conjugation reversing that root has the stated sign. -/
theorem realDeterminantParityOnTheLocalComplexConjugation433
    {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (hw : w.IsReal)
    (b : ℕ) :
    ∃ (χ : Gal(AlgebraicClosure w.Completion/w.Completion) →* ℤˣ)
      (i : AlgebraicClosure w.Completion), IsLocallyConstant χ ∧ i^2 = -1 ∧
      (∃ g : Gal(AlgebraicClosure w.Completion/w.Completion), g i = -i) ∧
      ∀ g : Gal(AlgebraicClosure w.Completion/w.Completion), g i = -i → χ g = (-1 : ℤˣ)^b := by
  classical
  let F := w.Completion
  let L := AlgebraicClosure w.Completion
  let : CharZero w.Completion := Algebra.charZero_of_charZero K _
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : 0 < 2)
  have ine : i ≠ 0 := by
    intro h
    simp [h] at hi
  have flips : ∃ g : Gal(L/F), g i = -i := by
    by_contra none
    have fixed : ∀ g : Gal(L/F), g i = i := fun g => by
      have sq : (g i)^2 = i^2 := by rw [← map_pow, hi, map_neg, map_one]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right (fun h => none ⟨g,h⟩)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed i).2 fixed
    have yy : y^2 = -1 := (algebraMap F L).injective (by rw [map_pow, hy, hi, map_neg, map_one])
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have hreal : (e y)^2 = -1 := by rw [← map_pow, yy, map_neg, map_one]
    nlinarith [sq_nonneg (e y)]
  have rad : (i^b)^2 = algebraMap F L ((-1:F)^b) := by
    rw [← pow_mul, mul_comm b 2, pow_mul, hi, map_pow, map_neg, map_one]
  let χ := actualQuadraticRootSign ((-1:F)^b) (i^b) (pow_ne_zero b ine) rad
  refine ⟨χ, i, actualQuadraticRootSign_locallyConstant _ _ _ _, hi, flips, fun g flip => ?_⟩
  have act := actualQuadraticRootSign_action ((-1:F)^b) (i^b) (pow_ne_zero b ine) rad g
  have eq : (((χ g : ℤ) : L)) = ((-1:L)^b) := by
    apply mul_right_cancel₀ (pow_ne_zero b ine)
    rw [← act, map_pow, flip, ← neg_one_mul i, mul_pow]
  apply Units.ext
  change (χ g : ℤ) = (-1 : ℤ)^b
  exact_mod_cast eq

#print axioms realDeterminantParityOnTheLocalComplexConjugation433
end LiftingAudit.NumberField

noncomputable section
namespace LiftingAudit.NumberField
open _root_.NumberField IsDedekindDomain GroundTheory.ProfCoh

/-- Translate a quotient of *units* that is a square into the equality in the completed field
needed to compare the two actions on their respective roots. -/
private theorem localSquareEquation {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Kˣ) (b u : Fˣ)
    (hu : u ^ 2 = Units.map (algebraMap K F).toMonoidHom a * b⁻¹) :
    algebraMap K F (a : K) = (u : F) ^ 2 * (b : F) := by
  have eq : u ^ 2 * b = Units.map (algebraMap K F).toMonoidHom a := by
    rw [hu, inv_mul_cancel_right]
  exact (congrArg Units.val eq).symm

private theorem localSquareSignRepresentative {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F]
    (χ : Gal(AlgebraicClosure F/F) →* ℤˣ) (hχ : IsLocallyConstant χ) :
    ∃ (b : Fˣ) (y : AlgebraicClosure F), y ≠ 0 ∧ y^2 = algebraMap F (AlgebraicClosure F) (b : F) ∧
      ∀ g, g y = ((χ g : ℤ) : AlgebraicClosure F) * y := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  exact localIntegerSignHasAnActualQuadraticRadical433 χ hχ

/-- For a number field, all prescribed continuous finite and real local signs extend to one
locally constant character on the original algebraic closure. The local restrictions are computed
with the arbitrary supplied embeddings and on the entire local absolute Galois groups. -/
theorem theOriginalFiniteAndRealDeterminantSignsExtendToTheGivenNumberFieldClosure433
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset (InfinitePlace K))
    (realPlaces : ∀ w : T, w.1.IsReal)
    (finiteEmbedding : (v : S) → Ω →ₐ[K] AlgebraicClosure (v.1.adicCompletion K))
    (realEmbedding : (w : T) → Ω →ₐ[K] AlgebraicClosure w.1.Completion)
    (finiteSign : (v : S) → Gal(AlgebraicClosure (v.1.adicCompletion K)/v.1.adicCompletion K) →* ℤˣ)
    (realSign : (w : T) → Gal(AlgebraicClosure w.1.Completion/w.1.Completion) →* ℤˣ)
    (finiteLC : ∀ v, IsLocallyConstant (finiteSign v))
    (realLC : ∀ w, IsLocallyConstant (realSign w)) :
    ∃ s : Gal(Ω/K) →* ℤˣ, IsLocallyConstant s ∧
      (∀ v : S, s.comp (decompHom (v.1.adicCompletion K) (finiteEmbedding v)) = finiteSign v) ∧
      (∀ w : T, s.comp (decompHom w.1.Completion (realEmbedding w)) = realSign w) := by
  classical
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let : CharZero Ω := Algebra.charZero_of_charZero K Ω
  choose bf yf _ hf2 hfAct using fun v : S =>
    localSquareSignRepresentative (K:=K) (finiteSign v) (finiteLC v)
  choose br yr _ hr2 hrAct using fun w : T =>
    localSquareSignRepresentative (K:=K) (realSign w) (realLC w)
  obtain ⟨a,finite,real⟩ := actualLocalSquareClassesHaveOneNumberFieldRepresentative433 S T realPlaces bf br
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (a : K)) (by decide : 0 < 2)
  have xne : x ≠ 0 := by
    rintro rfl
    exact ((map_ne_zero _).2 a.ne_zero) (hx.symm.trans (zero_pow (by decide)))
  refine ⟨actualQuadraticRootSign (a:K) x xne hx,
    actualQuadraticRootSign_locallyConstant (a:K) x xne hx, ?_, ?_⟩
  · intro v
    let : CharZero (v.1.adicCompletion K) := Algebra.charZero_of_charZero K _
    obtain ⟨u,hu⟩ := finite v
    exact actualQuadraticRootSign_restrict_of_squareClass (a:K) x xne hx (finiteEmbedding v)
      (finiteSign v) (localSquareEquation a (bf v) u hu) (yf v) (hf2 v) (hfAct v)
  · intro w
    let : CharZero w.1.Completion := Algebra.charZero_of_charZero K _
    obtain ⟨u,hu⟩ := real w
    exact actualQuadraticRootSign_restrict_of_squareClass (a:K) x xne hx (realEmbedding w)
      (realSign w) (localSquareEquation a (br w) u hu) (yr w) (hr2 w) (hrAct w)

#print axioms theOriginalFiniteAndRealDeterminantSignsExtendToTheGivenNumberFieldClosure433
end LiftingAudit.NumberField

noncomputable section
namespace LiftingAudit.NumberField
open _root_.NumberField IsDedekindDomain GroundTheory.ProfCoh

theorem theParityAtEachRealPlaceAndAllGivenFiniteLocalSignsHaveOneAbsoluteExtension433
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset (InfinitePlace K))
    (realPlaces : ∀ w : T, w.1.IsReal) (b : T → ℕ)
    (finiteEmbedding : (v : S) → Ω →ₐ[K] AlgebraicClosure (v.1.adicCompletion K))
    (realEmbedding : (w : T) → Ω →ₐ[K] AlgebraicClosure w.1.Completion)
    (finiteSign : (v : S) → Gal(AlgebraicClosure (v.1.adicCompletion K)/v.1.adicCompletion K) →* ℤˣ)
    (finiteLC : ∀ v, IsLocallyConstant (finiteSign v)) :
    ∃ s : Gal(Ω/K) →* ℤˣ, IsLocallyConstant s ∧
      (∀ v : S, s.comp (decompHom (v.1.adicCompletion K) (finiteEmbedding v)) = finiteSign v) ∧
      ∀ w : T, ∃ i : AlgebraicClosure w.1.Completion, i ^ 2 = -1 ∧
        (∃ g : Gal(AlgebraicClosure w.1.Completion/w.1.Completion), g i = -i) ∧
        ∀ g : Gal(AlgebraicClosure w.1.Completion/w.1.Completion), g i = -i →
          s (decompHom w.1.Completion (realEmbedding w) g) = (-1 : ℤˣ) ^ b w := by
  classical
  choose χ i lc hi flip value using fun w : T =>
    realDeterminantParityOnTheLocalComplexConjugation433 w.1 (realPlaces w) (b w)
  obtain ⟨s,hs,hf,hr⟩ := theOriginalFiniteAndRealDeterminantSignsExtendToTheGivenNumberFieldClosure433
    S T realPlaces finiteEmbedding realEmbedding finiteSign χ finiteLC lc
  exact ⟨s,hs,hf,fun w => ⟨i w, hi w, flip w, fun g hg =>
    (DFunLike.congr_fun (hr w) g).trans (value w g hg)⟩⟩

#print axioms theParityAtEachRealPlaceAndAllGivenFiniteLocalSignsHaveOneAbsoluteExtension433
end LiftingAudit.NumberField
