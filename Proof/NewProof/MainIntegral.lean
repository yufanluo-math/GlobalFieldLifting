module

public import NewProof.MainOne
public import NewProof.MainInertia
public import NFResidueTensor
public import MainNumberFiveSecondInvert433
public import WittResidueTower433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Put the solution over the literal integral closure of the p-adic
integers. All the coefficient diagrams commute, and the coordinate
identity gives the specified isomorphism of the residual representations. -/
noncomputable section
namespace NewProof.Number
open Matrix IsLocalRing NewProof.Local NewProof.Framed NewProof.Tower
open NewProof.Selmer.Number LiftingAudit LiftingCharZero.PadicFixedDeterminant
open NumberField
open scoped Padic Classical MatrixGroups
set_option maxRecDepth 9000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
    {M : Orientation K}
    (u : ∀ v : FinPlace K, FinEmbedding (AlgebraicClosure K) v)
    (l : ∀ w : InfinitePlace K, InfEmbedding (AlgebraicClosure K) w)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ext" => IntermediateField k (AlgebraicClosure k)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}


open IsDedekindDomain WittFractionPadicBase
open scoped TensorProduct
local notation "W₀" => WittVector p k
local notation "E₀" => FractionRing (W₀)
variable {L E : Type} [Field L] [Finite L] [CharP L p]
    [Field E] [CharZero E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
local notation "F" => WittFiniteSpectralCarrier433 p L E
local notation "V" => wittBaseField p L

variable (p) in
def Conclusion (ρ₀ : Γ →* GL (Fin n) k) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (E₀) E)
    (_ : Algebra ℚ_[p] (E₀)) (_ : Algebra ℚ_[p] E) (_ : Algebra ℤ_[p] E),
    IsLocalization.Away ((p) : W₀) (E₀) ∧
    Module.Finite ℚ_[p] (E₀) ∧ Module.Finite (E₀) E ∧ Module.Finite ℚ_[p] E ∧
    IsScalarTower ℚ_[p] (E₀) E ∧ IsScalarTower ℤ_[p] ℚ_[p] E ∧
    let R := ↥(integralClosure ℤ_[p] E)
    ∃ (_ : IsDiscreteValuationRing R),
      letI : TopologicalSpace R := (maximalIdeal R).adicTopology
      IsAdicComplete (maximalIdeal R) R ∧ Module.Finite ℤ_[p] R ∧
      Finite (ResidueField R) ∧ CharP (ResidueField R) (p) ∧
      ∃ (j : W₀ →+* R) (i : k →+* ResidueField R)
        (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) R),
        Function.Injective j ∧ Function.Injective i ∧
        (∀ x : W₀, algebraMap R E (j x) = algebraMap (E₀) E (algebraMap (W₀) (E₀) x)) ∧
        (∀ x : W₀, residue R (j x) = i (WittVector.constantCoeff x)) ∧
        Continuous ρ ∧
        (∀ g, ∀ a b : Fin n, residue R ((ρ g).val a b) = i ((ρ₀ g).val a b)) ∧
        (letI : Algebra k (ResidueField R) := i.toAlgebra
         ∃ e : (ResidueField R ⊗[k] (Fin n → k)) ≃ₗ[ResidueField R] (Fin n → ResidueField R),
           (∀ t x a, e (t ⊗ₜ[k] x) a = i (x a) * t) ∧
           ∀ g z, e ((Matrix.toLin' (ρ₀ g).val).baseChange (ResidueField R) z) =
             Matrix.toLin' (GeneralLinearGroup.map (residue R) (ρ g)).val (e z)) ∧
        ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
          ∀ v ∉ S, ∀ w : ValuationSubring (AlgebraicClosure K),
            w.comap (algebraMap K (AlgebraicClosure K)) = (v.valuation K).valuationSubring →
            ∀ g : w.decompositionSubgroup K, g ∈ w.inertiaSubgroup K → ρ g.val = 1

private theorem identify {B : Type} [Field B] (A A' : Subring B) (he : A = A') :
    ∃ e : A ≃+* A', ∀ x : A, (e x).val = x.val := by
  subst A'
  exact ⟨RingEquiv.refl A, fun _ => rfl⟩

omit [Finite k] [Finite L] in
theorem padic_commutes (ι : k →+* L) (x : ℚ_[p]) :
    rationalPadicMap p L x = wittFractionMap p ι (rationalPadicMap p k x) := by
  have h : residuePrimeMap p L = ι.comp (residuePrimeMap p k) := Subsingleton.elim _ _
  unfold rationalPadicMap
  rw [h,wittFractionMap_comp433]
  rfl


theorem SpectralLift.conclusion {ι : k →+* L} (h : SpectralLift u p ρ L ι E) :
    Conclusion p ρ := by
  obtain ⟨dvr,e,witt,_,adic,U,cu,red,ram⟩ := h
  let O := O[L,E]
  let : CharZero F := ‹CharZero E›
  let : Algebra E₀ F := wittResidueRestrictedAlgebra433 p ι F
  let : Algebra ℚ_[p] E₀ := wittFractionPadicAlgebra p k
  let : Algebra ℚ_[p] F := extensionPadicAlgebra p L F
  let : Algebra ℤ_[p] F := spectralPadic p L E
  let : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ_[p] E₀ F := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap V F) (padic_commutes ι x)
  let : Module.Finite E₀ F := wittResidueRestricted_finite433 p ι F
  let : Module.Finite ℚ_[p] E₀ := wittFraction_finiteDimensional p k
  let : Module.Finite ℚ_[p] F := extension_finiteDimensional p L F
  let R := ↥(integralClosure ℤ_[p] F)
  obtain ⟨rdvr,rf,ri⟩ := LiftingAudit.NumberField.actualFinitePadicFieldIntegralClosureIsFiniteDVR433 p F
  obtain ⟨rc,rf',rp⟩ := LiftingAudit.NumberField.finitePadicCoefficientDVRCompleteAndFiniteResidue433 p R ri
  obtain ⟨f,hf⟩ := identify O (integralClosure ℤ_[p] F).toSubring ball_eq
  let : IsLocalHom f.toRingHom := f.surjective.isLocalHom
  let : TopologicalSpace R := (maximalIdeal R).adicTopology
  let j := f.toRingHom.comp ((wittFiniteExtension_integerMap433 p L E).comp (WittVector.map ι))
  let s := ResidueField.map f.toRingHom
  let i := s.comp (e.toRingHom.comp ι)
  let A := (GeneralLinearGroup.map f.toRingHom).comp U
  have cf : Continuous f.toRingHom := local_continuous _ adic rfl
  have compat (x : O) : residue R (f x) = s (residue O x) :=
    (ResidueField.map_residue f.toRingHom x).symm
  have agree (x : W₀) : algebraMap R F (j x) = algebraMap E₀ F (algebraMap W₀ E₀ x) := by
    refine (hf _).trans ?_
    exact (wittResidueRestricted_algebraMap433 p ι F x).symm
  have rA (g : Γ) (a b : Fin n) : residue R ((A g).val a b) = i ((ρ g).val a b) := by
    exact (compat ((U g).val a b)).trans (congrArg s (congrArg (fun y => y.val a b) (red g)))
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    LiftingAudit.NumberField.SelmerOriginalPrime.mainNumberFiveSecondInvertBase433 p k,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,rdvr,rc,rf,rf',rp,
    j,i,A,?_,i.injective,agree,?_,cf.generalLinearGroup_map.comp cu,rA,
    NumberFieldConclusion.residueTensorEquiv i (residue R) ρ A rA,ramification u U,ram,?_⟩
  · intro x y hxy
    exact IsFractionRing.injective W₀ E₀ ((algebraMap E₀ F).injective
      ((agree x).symm.trans ((congrArg (algebraMap R F) hxy).trans (agree y))))
  · intro x
    exact (compat _).trans (congrArg s (DFunLike.congr_fun witt (WittVector.map ι x)))
  · intro v hv w hw g hg
    have h₀ : finInertia v ≤ (U.comp (atFin (u v))).ker := by
      by_contra h'
      exact hv h'
    exact (congrArg (GeneralLinearGroup.map f.toRingHom) (all_inertia v (u v) U h₀ w hw g hg)).trans
      (map_one _)

#print axioms SpectralLift.conclusion
end NewProof.Number
end
