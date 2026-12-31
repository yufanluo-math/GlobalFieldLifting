module

public import NewProof.FramedNeighborhood
public import NewProof.FramedSpectralOrder
public import NFBridge_BIPWittSpectralPointsInEveryChosenCyclotomicLevel433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A smooth framed point in a specified cyclotomic field

The selected equation minor is nonzero at the very same specialization
that supplies the matrix chart and determinant. The residue-field
section and its inverse are retained.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open scoped MvPowerSeries.WithPiTopology Topology Classical

variable {p : ℕ} [Fact p.Prime] {k G n B : Type} [Field k]
    [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)] [CommRing B] [IsLocalRing B]
    [Algebra (WittVector p k) B] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
    {β : G →* GL n k} {T : Finset G} {b d : ℕ}
local notation "W" => WittVector p k
local notation "P" => MvPowerSeries (Coord T n) W

def Point (M : EntryChart (B := B) p β T b d) (F : Fin b → P) (col : Fin b ↪ Coord T n)
    {L : Type} [Field L] [Finite L] [CharP L p] (jL : k →+* L)
    (E : Type) [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    (ζ : E) : Prop :=
  let : DecidableEq (Coord T n) := fun a b => Classical.propDecidable (a = b)
  let K := WittFiniteSpectralCarrier433 p L E
  let O := ultrametricIntegralRing433 K
  let incL := wittFiniteExtension_integerMap433 p L E
  let inc := incL.comp (WittVector.map jL)
  let υ := {i : Coord T n // i ∉ Set.range col}
  let e := selectedColumnsEquiv433 col
  let F' (i : Fin b) := renameEquiv W e.symm (F i)
  (letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E;
    O = (Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E)).toSubring) ∧
  ∃ (π : O) (sec : L →+* ResidueField O) (er : ResidueField O ≃+* L)
    (θ : (ResidueField O)ˣ →* Oˣ) (a : (Fin b ⊕ υ) → O) (φ : B →+* O),
    (π : K) = (ζ - 1 : E) ∧ IsDiscreteValuationRing O ∧
    maximalIdeal O = Ideal.span ({π} : Set O) ∧ Irreducible π ∧
    IsAdic (maximalIdeal O) ∧ IsAdicComplete (maximalIdeal O) O ∧
    (residue O).comp incL = sec.comp WittVector.constantCoeff ∧
    (∀ x, er (sec x) = x) ∧ (∀ v, Units.map (residue O).toMonoidHom (θ v) = v) ∧
    (∀ v : Lˣ, (θ (Units.map sec.toMonoidHom v)).val = incL (WittVector.teichmuller p v.val)) ∧
    (Units.map inc.toMonoidHom).comp (teichDet p β) =
      θ.comp ((Units.map (sec.comp jL)).comp (GeneralLinearGroup.det.comp β)) ∧
    (∀ i, a i ∈ Ideal.span ({π} : Set O)) ∧ (∀ i, ‖a i‖ < 1) ∧
    (∀ i, eval₂ inc a (F' i) = 0) ∧ eval₂ inc a (formalSelectedJacobianDet F') ≠ 0 ∧
    Continuous φ ∧ φ.comp (algebraMap W B) = inc ∧
    (residue O).comp φ = (sec.comp jL).comp M.chart.residue ∧
    (∀ f, φ (M.chart.evaluate f) = eval₂ inc (a ∘ e.symm) f) ∧
    Nonempty (EntryParameters O.subtype β (sec.comp jL)
      ((Units.map inc.toMonoidHom).comp (teichDet p β)) T υ (transportRep φ M.chart.universal))

theorem point_of_spectral [ContinuousInv G] (M : EntryChart (B := B) p β T b d)
    (hW : IsAdic (Ideal.span ({(p:W)} : Set W)))
    (F : Fin b → P) (u : (P ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B)
    (he : ∀ f, u (Ideal.Quotient.mk _ f) = M.chart.evaluate f)
    (col : Fin b ↪ Coord T n)
    {L : Type} [Field L] [Finite L] [CharP L p] (jL : k →+* L)
    (E : Type) [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    {s : ℕ} (ζ : E) (hz : IsPrimitiveRoot ζ (p^(s+1)))
    (h : wittActualCyclotomicSpectralPoint433 M.chart F col jL E ζ) :
    Point M F col jL E ζ := by
  let : DecidableEq (Coord T n) := fun a b => Classical.propDecidable (a = b)
  let K := WittFiniteSpectralCarrier433 p L E
  let O := ultrametricIntegralRing433 K
  let W₁ := WittVector p L
  let incL := wittFiniteExtension_integerMap433 p L E
  let inc := incL.comp (WittVector.map jL)
  let : WithIdeal W₁ := ⟨Ideal.span ({(p : W₁)} : Set W₁)⟩
  have hW₁ : IsAdic (Ideal.span ({(p : W₁)} : Set W₁)) := rfl
  have hinc : Continuous inc := (wittFiniteExtension_integerMap_continuous433 p L E hW₁).comp
    (continuous_wittMap_of_isAdic433 jL hW hW₁)
  obtain ⟨hO,π,a,sec,φ,hπ,hmem,ha,hzero,hminor,hχ,hsL,hs,hc,hφ,hr,hev,hρ⟩ := h
  obtain ⟨hd,hm,hir,hi,hcom⟩ := spectral_order hO π hπ hz
  let : Algebra W₁ E := wittAlgebraOfExtension p L E
  have hgen (x : O) : (x:K) ∈ Algebra.adjoin W₁ ({ζ - 1} : Set E) := by
    change (x:K) ∈ (Algebra.adjoin W₁ ({ζ - 1} : Set E)).toSubring
    rw [← hO]
    exact x.prop
  have sur : Function.Surjective sec :=
    cyclotomic_residue_surjective (E := E) (π := π) hsL O.subtype Subtype.val_injective
      (fun _ => rfl) hπ hz.pow_eq_one hgen
  obtain ⟨er,θ,her,hθ,hteich,hdet⟩ :=
    teich_section (k := k) (G := G) (n := n) hsL sur
  let : IsDiscreteValuationRing O := hd
  let : Finite (ResidueField O) := Finite.of_injective er er.injective
  let : IsAdicComplete (maximalIdeal O) O := hcom
  refine ⟨hO,π,sec,er,θ,a,φ,hπ,hd,hm,hir,hi,hcom,hsL,her,hθ,hteich,hdet jL β,
    hmem,ha,hzero,hminor,hc,hφ,hr,hev,?_⟩
  exact neighborhood M F u he (selectedColumnsEquiv433 col) inc hinc hs hi a ha hχ φ hev hρ

#print axioms point_of_spectral
end NewProof.Framed
