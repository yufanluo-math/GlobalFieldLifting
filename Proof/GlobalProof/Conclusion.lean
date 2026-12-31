module

public import GlobalProof.Finiteness
public import NewProof.MainIntegral

@[expose] public section


/-!
# The integral lift and ranks zero and one

The statement uses all prolongations of nontrivial valuation rings.
The coefficient comparison is independent of the global base field.
The low-rank proof uses finite ramification for a locally constant
representation of the absolute Galois group of a function field.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix IsLocalRing NewProof.Local NewProof.Framed NewProof.Tower
open LiftingAudit LiftingCharZero.PadicFixedDeterminant
open scoped Padic Classical MatrixGroups TensorProduct
set_option maxRecDepth 9000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000
set_option Elab.async false

variable {K : Type} [Field K] {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

def SpectralLift (p : ℕ) [Fact p.Prime] (ρ : Γ →* GL (Fin n) k) [CharP k p]
    (L : Type) [Field L] [Finite L] [CharP L p] (ι : k →+* L)
    (E : Type) [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E] : Prop :=
  let R := ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
  ∃ (_ : IsDiscreteValuationRing R) (e : L ≃+* ResidueField R),
    (residue R).comp (wittFiniteExtension_integerMap433 p L E) =
      e.toRingHom.comp WittVector.constantCoeff ∧
    IsAdicComplete (maximalIdeal R) R ∧ IsAdic (maximalIdeal R) ∧
    ∃ U : Γ →* GL (Fin n) R, Continuous U ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U g) =
        GeneralLinearGroup.map (e.toRingHom.comp ι) (ρ g)) ∧
      ∃ S : Finset (FinPrime K), S.Nonempty ∧ ∀ v ∉ S, Unramified U v

section
open WittFractionPadicBase
local notation "W₀" => WittVector p k
local notation "E₀" => FractionRing (W₀)
variable {L E : Type} [Field L] [Finite L] [CharP L p]
    [Field E] [CharZero E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
local notation "F" => WittFiniteSpectralCarrier433 p L E
local notation "V" => wittBaseField p L

/-- The full integral lifting conclusion with residual tensor comparison. -/
def Conclusion (p : ℕ) [Fact p.Prime] {K k : Type} [Field K] [Field k] [Finite k]
    [CharP k p] {n : ℕ} (ρ₀ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (FractionRing (WittVector p k)) E)
    (_ : Algebra ℚ_[p] (FractionRing (WittVector p k))) (_ : Algebra ℚ_[p] E) (_ : Algebra ℤ_[p] E),
    IsLocalization.Away ((p) : (WittVector p k)) (FractionRing (WittVector p k)) ∧
    Module.Finite ℚ_[p] (FractionRing (WittVector p k)) ∧ Module.Finite (FractionRing (WittVector p k)) E ∧ Module.Finite ℚ_[p] E ∧
    IsScalarTower ℚ_[p] (FractionRing (WittVector p k)) E ∧ IsScalarTower ℤ_[p] ℚ_[p] E ∧
    let R := ↥(integralClosure ℤ_[p] E)
    ∃ (_ : IsDiscreteValuationRing R),
      letI : TopologicalSpace R := (maximalIdeal R).adicTopology
      IsAdicComplete (maximalIdeal R) R ∧ Module.Finite ℤ_[p] R ∧
      Finite (ResidueField R) ∧ CharP (ResidueField R) (p) ∧
      ∃ (j : (WittVector p k) →+* R) (i : k →+* ResidueField R)
        (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) R),
        Function.Injective j ∧ Function.Injective i ∧
        (∀ x : (WittVector p k), algebraMap R E (j x) = algebraMap (FractionRing (WittVector p k)) E (algebraMap (WittVector p k) (FractionRing (WittVector p k)) x)) ∧
        (∀ x : (WittVector p k), residue R (j x) = i (WittVector.constantCoeff x)) ∧
        Continuous ρ ∧
        (∀ g, ∀ a b : Fin n, residue R ((ρ g).val a b) = i ((ρ₀ g).val a b)) ∧
        (letI : Algebra k (ResidueField R) := i.toAlgebra
         ∃ e : (ResidueField R ⊗[k] (Fin n → k)) ≃ₗ[ResidueField R] (Fin n → ResidueField R),
           (∀ t x a, e (t ⊗ₜ[k] x) a = i (x a) * t) ∧
           ∀ g z, e ((Matrix.toLin' (ρ₀ g).val).baseChange (ResidueField R) z) =
             Matrix.toLin' (GeneralLinearGroup.map (residue R) (ρ g)).val (e z)) ∧
        ∃ S : Finset (FinPrime K), S.Nonempty ∧ ∀ v ∉ S, Unramified ρ v

private theorem identify {B : Type} [Field B] (A A' : Subring B) (he : A = A') :
    ∃ e : A ≃+* A', ∀ x : A, (e x).val = x.val := by
  subst A'
  exact ⟨RingEquiv.refl A, fun _ => rfl⟩

theorem SpectralLift.conclusion {ι : k →+* L} (h : SpectralLift p ρ L ι E) :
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
    congrArg (algebraMap V F) (NewProof.Number.padic_commutes ι x)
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
    NumberFieldConclusion.residueTensorEquiv i (residue R) ρ A rA,?_⟩
  · intro x y hxy
    exact IsFractionRing.injective W₀ E₀ ((algebraMap E₀ F).injective
      ((agree x).symm.trans ((congrArg (algebraMap R F) hxy).trans (agree y))))
  · intro x
    exact (compat _).trans (congrArg s (DFunLike.congr_fun witt (WittVector.map ι x)))
  · obtain ⟨S,hS,hU⟩ := ram
    exact ⟨S,hS,fun v hv w hw g hg =>
      (congrArg (GeneralLinearGroup.map f.toRingHom) (hU v hv w hw g hg)).trans (map_one _)⟩

#print axioms SpectralLift.conclusion
end

variable (C : Type) [Field C] [Finite C] [Algebra (RatFunc C) K] [FunctionField C K]
include C

variable (p) in
theorem small (hn : n ≤ 1) (ha : IsLocallyConstant ρ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p k) E)
      (_ : Module.Finite (wittBaseField p k) E), SpectralLift p ρ k (RingHom.id k) E := by
  obtain ⟨z,hz⟩ := root p k 0
  obtain ⟨E,fe,ce,ae,me,⟨V⟩⟩ := layer (L:=k) hz
  let R := O[k,E]
  let ι := V.sec.toRingHom
  let μ := V.teich.comp (GeneralLinearGroup.det.comp (GeneralLinearGroup.map (n:=Fin n) ι))
  let T := (Units.map (Matrix.scalar (Fin n) : R →+* Matrix (Fin n) (Fin n) R).toMonoidHom).comp μ
  let U := T.comp ρ
  have lc : IsLocallyConstant U := ha.comp T
  obtain ⟨v₀⟩ := GlobalProof.nonempty_prime C (K:=K)
  have hS := GlobalProof.finite_ramification_lc C lc
  refine ⟨E,fe,ce,ae,me,V.dvr,V.sec,V.witt,V.complete,V.adic,U,lc.continuous,?_,
    insert v₀ hS.toFinset,Finset.insert_nonempty _ _,?_⟩
  case refine_2 =>
    intro v hv
    by_contra he
    exact hv (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr he))
  intro g
  apply Units.ext
  let A := GeneralLinearGroup.map ι (ρ g)
  let t := GeneralLinearGroup.det A
  change Matrix.map (Matrix.scalar (Fin n) (V.teich t).val) (residue R) = A.val
  rw [← NewProof.Number.small_matrix A hn]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.map_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
    exact V.teich_red _
  · simp [Matrix.scalar_apply,h]

variable (p) in
theorem one [TopologicalSpace k] [DiscreteTopology k] (hn : n ≤ 1) (h : Continuous ρ) :
    Conclusion p ρ := by
  have ha := (IsLocallyConstant.of_discrete (id : GL (Fin n) k → GL (Fin n) k)).comp_continuous h
  obtain ⟨E,_,_,_,_,q⟩ := small p C hn (ρ := ρ) ha
  exact q.conclusion

#print axioms GlobalProof.FF.one
end GlobalProof.FF
end
