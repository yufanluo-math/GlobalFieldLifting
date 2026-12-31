module

public import NewProof.TowerScalars
public import NewProof.Framed

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The same Teichmüller character is used for all local representations
in a layer, independently of the chosen chart and decomposition group. -/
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

namespace Layer
variable (U : Layer p s L z D)

def teich (U : Layer p s L z D) : (ResidueField O[D])ˣ →* O[D]ˣ :=
  Units.map (inc[D].toMonoidHom.comp
    ((WittVector.teichmuller p).comp U.sec.symm.toRingHom.toMonoidHom))

theorem teich_red (x : (ResidueField O[D])ˣ) :
    residue O[D] (U.teich x).val = x.val := by
  change residue O[D] (inc[D] (WittVector.teichmuller p (U.sec.symm x.val))) = _
  rw [show residue O[D] (inc[D] _) = _ from DFunLike.congr_fun U.witt _]
  change U.sec (WittVector.constantCoeff _) = _
  exact (congrArg U.sec (WittVector.teichmuller_coeff_zero p _)).trans (U.sec.apply_symm_apply _)

def residual (U : Layer p s L z D) (j : k →+* L) (ρ : G →* GL ι k) :
    G →* GL ι (ResidueField O[D]) :=
  (GeneralLinearGroup.map (U.sec.toRingHom.comp j)).comp ρ

theorem teich_lift [CharP k p] {j : k →+* L} {ρ : G →* GL ι k}
    {v : H →* G} {σ : H →* GL ι O[D]}
    (Hσ : Lifts (ρ.comp v) (U.sec.toRingHom.comp j)
      ((Units.map (inc[D].comp (WittVector.map j)).toMonoidHom).comp (teichDet p (ρ.comp v))) σ) :
    Local.LiftAt (U.residual j ρ) (U.teich.comp (GeneralLinearGroup.det.comp (U.residual j ρ))) v σ := by
  refine ⟨Hσ.1,fun g => DFunLike.congr_fun Hσ.2.2 g,?_⟩
  intro g
  have h := DFunLike.congr_fun Hσ.2.1 g
  rw [show GeneralLinearGroup.det (σ g) = _ from h]
  change _ = U.teich (GeneralLinearGroup.det (GeneralLinearGroup.map _ (ρ (v g))))
  rw [GeneralLinearGroup.map_det]
  apply Units.ext
  let x := (GeneralLinearGroup.det (ρ (v g))).val
  change inc[D] (WittVector.map j (WittVector.teichmuller p x)) =
    inc[D] (WittVector.teichmuller p (U.sec.symm (U.sec (j x))))
  rw [WittVector.map_teichmuller,RingEquiv.symm_apply_apply]

include U in
omit [DecidableEq ι] in
theorem dyadic (hs : 0 < s) (hn : Fintype.card ι < p^s * (p-1)) (hp : p = 2) :
    letI := U.dvr
    ∃ (ξ : O[D]ˣ) (a e : ℕ), 0 < a ∧ IsPrimitiveRoot ξ.val (2^(a+1)) ∧
      Irreducible (ξ.val-1) ∧ IsDiscreteValuationRing.addVal O[D] 2 = e ∧ Fintype.card ι < e := by
  let : IsDiscreteValuationRing O[D] := U.dvr
  have hz := U.prim
  have he := cyclotomic_degree U.ir hz
  have hu := hz.isUnit (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  refine ⟨hu.unit,s,p^s * (p-1),hs,?_,?_,?_,hn⟩
  · rw [← hp]; exact hz
  · change Irreducible (1 + U.π - 1)
    rw [add_sub_cancel_left]; exact U.ir
  · simpa only [hp,Nat.cast_ofNat] using he

#print axioms teich_lift
#print axioms dyadic
end Layer
end NewProof.Tower
end
