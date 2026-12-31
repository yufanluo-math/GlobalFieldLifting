module

public import MarkedToralPrincipalPGroup433
public import MarkedToralIntegralContinuity433
public import GroundTheory.LocalFields.WildInertia
public import GroundTheory.ProfiniteCohomology.GaloisModules.FixedField

@[expose] public section


/-! A residually trivial integral local plan kills the actual wild inertia
subgroup when the coefficient prime is a unit at the local place. The
factorization is an equality on the original absolute group at every element. -/
noncomputable section
namespace LiftingAudit
open GroundTheory.LocalField GroundTheory.ProfCoh IntermediateField InfiniteGalois ValuativeRel Matrix
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option hygiene false
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
local notation "G" => Gal(Ω / K)
local notation "W" => wildInertiaGroup K Ω
variable (p : ℕ) [Fact p.Prime]

theorem markedToral_wildInKernelOfPrimaryQuotient433 {H : Type} [Group H]
    (f : G →* H) (hf : IsLocallyConstant f) (hc : p.Coprime (ringChar 𝓀[K]))
    (hp : ∀ g : G, ∃ d : ℕ, (f g)^(p^d)=1) : W ≤ f.ker := by
  let U : OpenNormalSubgroup G :=
    { toSubgroup := f.ker, isOpen' := hf.isOpen_fiber 1, isNormal' := inferInstance }
  let L := fixedField (U : Subgroup G)
  let : FiniteDimensional K L := finiteDimensional_fixedField_openNormalSubgroup U
  let : IsGalois K L := isGalois_fixedField_openNormalSubgroup U
  have grp : IsPGroup p (G ⧸ (U : Subgroup G)) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨d,hg⟩ := hp g
      refine ⟨d,?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change f (g^(p^d))=1
      rw [map_pow,hg]
  have pg : IsPGroup p Gal(L/K) := grp.of_equiv (quotientEquivGal U)
  obtain ⟨n,hcard⟩ := pg.exists_card_eq
  have hdeg : Module.finrank K L = p^n := (IsGalois.card_aut_eq_finrank K L).symm.trans hcard
  have hT : IsTameSubextension L := by
    refine ⟨inferInstance,fun _ _ _ _ => ?_⟩
    apply Nat.Coprime.of_dvd_left (show ramificationIndex K L ∣ Module.finrank K L from
      ⟨residueDegree K L, (ramificationIndex_mul_residueDegree K L).symm⟩)
    rw [hdeg]
    exact hc.pow_left n
  have hle : W ≤ L.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hT.le_tameExtension
  change W ≤ (U : Subgroup G)
  exact (fixingSubgroup_fixedField_openNormalSubgroup U) ▸ hle

variable {O I k : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
  [Field k] [CharP k p] [Fintype I] [DecidableEq I]

theorem markedToral_absoluteWildFactor433 (hu : IsUnit (p : 𝒪[K]))
    (π : O) (hπ : Irreducible π) (e : PrincipalAdicQuotient π 1 ≃+* k)
    (P : G →* GL I O) (cP : Continuous P)
    (hs : ∀ g : G, GeneralLinearGroup.map (principalAdicMk π 1) (P g)=1) :
    (∀ g : G, g∈W → P g=1) ∧
    ∃ Q : (G ⧸ W) →* GL I O, Continuous Q ∧ Q.comp (QuotientGroup.mk' W)=P ∧
      ∀ g : G, Q (QuotientGroup.mk' W g)=P g := by
  have hn : (p : 𝓀[K]) ≠ 0 := by
    have h := hu.map (IsLocalRing.residue 𝒪[K])
    simpa only [map_natCast] using h.ne_zero
  have hprime : Nat.Prime (ringChar 𝓀[K]) := CharP.char_is_prime 𝓀[K] _
  have hc : p.Coprime (ringChar 𝓀[K]) :=
    ((Nat.Prime.coprime_iff_not_dvd hprime).2
      (fun d => hn ((CharP.cast_eq_zero_iff 𝓀[K] _ p).2 d))).symm
  have vanish (g : G) (hg : g∈W) : P g=1 := by
    apply markedToral_integralMatrixSeparated433 π hπ
    intro m
    let f := (GeneralLinearGroup.map (n := I) (principalAdicMk π (m+1))).comp P
    have hf : IsLocallyConstant f := (markedToral_finiteReductionLocallyConstant433 π hπ (m+1)).comp_continuous cP
    have hp (x : G) : ∃ d : ℕ, (f x)^(p^d)=1 := ⟨m,markedToral_principalPower433 π p e (P x) (hs x) m⟩
    exact markedToral_wildInKernelOfPrimaryQuotient433 p f hf hc hp hg
  let Q := QuotientGroup.lift W P vanish
  refine ⟨vanish,Q,?_,rfl,fun _ => rfl⟩
  exact (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr cP

#print axioms markedToral_wildInKernelOfPrimaryQuotient433
#print axioms markedToral_absoluteWildFactor433
end LiftingAudit
