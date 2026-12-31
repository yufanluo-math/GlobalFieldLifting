module

public import NewProof.TowerTeich

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single intermediate field works for a fixed local representation.
The level threshold may depend on the larger finite residue field, but
the allowed depth of the subsequent change of coefficients is arbitrary. -/
noncomputable section
namespace NewProof.Tower
open IsLocalRing LiftingCharZero.PadicFixedDeterminant LiftingAudit NewProof.Framed Matrix
open scoped Padic Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 3400000
variable {p s d h : ℕ} [Fact p.Prime] {L A : Type} [Field L] [Finite L] [CharP L p]
    [Field A] [Algebra (wittBaseField p L) A] {z z₀ : A}
    {ι k G H : Type} [Fintype ι] [DecidableEq ι] [Field k] [Group G] [Group H]
    [TopologicalSpace H]
local notation "W" => WittVector p L
local notation "Q" => wittBaseField p L
local notation "O[" D "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L D)
local notation "inc[" D "]" => wittFiniteExtension_integerMap433 p L D
variable {E D : Type} [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    [Field D] [Algebra (wittBaseField p L) D] [Module.Finite (wittBaseField p L) D]

def Eligible (p : ℕ) [Fact p.Prime] (ρ : G →* GL ι k) (v : H →* G) (b : ℕ)
    (L : Type) [Field L] [Finite L] [CharP L p] (j : k →+* L) (s : ℕ) : Prop :=
  ∀ {A : Type} [Field A] [Algebra (wittBaseField p L) A] {z z' : A}
    {D E : Type} [Field D] [CharZero D] [Algebra (wittBaseField p L) D]
    [Module.Finite (wittBaseField p L) D] [Field E] [Algebra (wittBaseField p L) E]
    [Module.Finite (wittBaseField p L) E] {r h : ℕ}
    (U : Layer p s L z D) (V : Layer p r L z' E)
    {B : Bootstrap.Parameters (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E))
      V.π p (r+1) h}, letI := V.dvr
    ∀ M : DeepMap B (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L D)),
    ∃ σ, Local.LiftAt (U.residual j ρ) (U.teich.comp (GeneralLinearGroup.det.comp
      (U.residual j ρ))) v σ ∧
      ∀ w : ℕ, ∃ a ≥ w, Nonempty (Local.Family V.π w a b (transportRep M.g σ))

variable [Finite k] [CharP k p] [Nonempty ι]
    {F : Type} [Field F] [CharZero F] [Algebra ℚ_[p] F] [Module.Finite ℚ_[p] F]
local notation "Ω" => AlgebraicClosure k

theorem one_prime (spl : FiniteSplitting) (mat : Matsumura212) (bip : BIP)
    (ρ : G →* GL ι k) (v : LocalGalois F →* G) (hc : IsLocallyConstant (ρ.comp v)) :
    ∃ l : IntermediateField k Ω, Finite l ∧ ∀ L : IntermediateField k Ω, ∀ [Finite L],
      l ≤ L → ∃ s₀, ∀ s ≥ s₀, Eligible p ρ v
        ((Fintype.card ι ^ 2 - 1) * (Module.finrank ℚ_[p] F + 1)) L (algebraMap k L) s := by
  let W₀ := WittVector p k
  let : WithIdeal W₀ := ⟨Ideal.span ({(p:W₀)} : Set W₀)⟩
  have hW : IsAdic (Ideal.span ({(p:W₀)} : Set W₀)) := rfl
  obtain ⟨T,hT,B,br,bl,ba,bt,btop,b,C,f,u,col,l,lf,lfn,lc,j,he,hd,h,_⟩ :=
    transverse p F k spl mat bip (ρ.comp v) hc
  let : Algebra k l := j.toAlgebra
  let : Module.Finite k l := Module.Finite.of_finite
  let i : l →ₐ[k] Ω := IsAlgClosed.lift
  have hf : Finite i.fieldRange := by
    let : Module.Finite k i.fieldRange := i.toLinearMap.finiteDimensional_range
    exact Finite.of_injective (Module.finBasis k i.fieldRange).equivFun
      (Module.finBasis k i.fieldRange).equivFun.injective
  refine ⟨i.fieldRange,hf,?_⟩
  intro L _ le
  let a := i.codRestrict L.toSubalgebra (fun x => le ⟨x,rfl⟩)
  have ha : a.toRingHom.comp j = algebraMap k L := RingHom.ext (fun x => a.commutes x)
  obtain ⟨s₀,_,hs⟩ := h L a.toRingHom
  refine ⟨s₀,?_⟩
  intro s h₀ A _ _ z z' D E _ _ _ _ _ _ _ r m U V τ
  let : IsDiscreteValuationRing (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)) := V.dvr
  let : Finite (ResidueField (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E))) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : IsAdicComplete (maximalIdeal (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E))) (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)) := V.complete
  intro M
  have pt := hs (s+1) (by omega) D U.ζ U.level
  rw [ha] at pt
  obtain ⟨σ,hσ,fam⟩ := point_family hT hW u he pt U.sec.toRingHom U.witt M.g M.inj M.cont
    M.ext.toRingHom (RingHom.ext M.res) V.π V.ir V.max V.adic
  rw [hd] at fam
  exact ⟨σ,U.teich_lift hσ,fam⟩

#print axioms one_prime
end NewProof.Tower
end
