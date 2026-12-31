module

public import NewProof.Proposition94
public import NewProof.Proposition101

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The passage to the spectral integer ring of a finite extension.
No local or global representation is among the duality premises. -/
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


def SelmerInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R],
    Function.Injective (algebraMap ℤ_[p] R) → ∀ π : R, Irreducible π → Duality u l p π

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
        GeneralLinearGroup.map (e.toRingHom.comp ι) (ρ g)) ∧ (ramification u U).Finite

omit [Fact p.Prime] in
theorem pullback {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] (A : Γ →* GL (Fin n) (ResidueField R)) {χ : Γ →* Rˣ}
    (H : FixedLift u l p M A χ) :
    ∃ U : Γ →* GL (Fin n) R, Continuous U ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U g) = A g) ∧ (ramification u U).Finite := by
  obtain ⟨S,P,ad,cp,_,hr⟩ := H
  refine ⟨P.comp ((places u l).proj S),cp.comp ((places u l).quotient S).continuous,hr,?_⟩
  refine (S.finite_toSet.preimage (f := Sum.inl) Sum.inl_injective.injOn).subset ?_
  intro v hv
  by_contra he
  apply hv
  intro x hx
  change P ((places u l).proj S ((places u l).loc (Sum.inl v) x)) = 1
  rw [(places u l).kill S (Sum.inl v) he x hx,map_one]

theorem higher (spl : FiniteSplitting) (mat : Matsumura212) (bip : BIP)
    (pres : M.Presentations p) (hwild : ∀ v h j, (pres v h j).W.Normal)
    (ar : Temporary.NumberLaws M (AlgebraicClosure K) p)
    (laws : SelmerInput u l p) (hn : 2 ≤ n) (ha : IsLocallyConstant ρ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (ι : k →+* L)
      (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p L) E)
      (_ : Module.Finite (wittBaseField p L) E), SpectralLift u p ρ L ι E := by
  obtain ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,big,_,H⟩ :=
    proposition_9_4 u l spl mat bip pres hwild ar hn ha
  let F := WittFiniteSpectralCarrier433 p L E
  let R := O[L,E]
  let : IsDiscreteValuationRing R := V.dvr
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  let : CompactSpace R := (compact_proper F V.adic).1
  have hcard : n^2 < Nat.card (ResidueField R) := by
    rw [← Nat.card_congr V.sec.toEquiv]
    exact big
  obtain ⟨alg,fin,inj,_⟩ := ball_scalars (p:=p) (L:=L) (E:=E)
  let : IsFractionRing R F := ball_fraction (p:=p) (L:=L) (E:=E)
  have fixed := proposition_10_1 F u l pres hwild (laws R inj V.π V.ir) inj
    (show Continuous (algebraMap R F) from continuous_subtype_val) V.ir V.adic hn hcard H
  exact ⟨L,inferInstance,fl,inferInstance,algebraMap k L,E,fe,ce,ae,me,
    V.dvr,V.sec,V.witt,V.complete,V.adic,pullback u l _ fixed⟩

#print axioms higher
end NewProof.Number
end
