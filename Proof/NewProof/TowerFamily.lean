module

public import NewProof.TowerChart

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The chart obtained in Theorem 3.1 gives a family at the same local
representation after a coefficient extension. No smoothness condition
at the high level is assumed. -/
noncomputable section
namespace NewProof.Tower
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open NewProof.Framed
open scoped MvPowerSeries.WithPiTopology Topology Classical Padic
variable {p : ℕ} [Fact p.Prime] {k G n : Type} [Field k]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
    {β : G →* GL n k}
local notation "W" => WittVector p k

variable {L E K' B : Type} [Field L] [Finite L] [CharP L p] [Field E]
    [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    [IsDiscreteValuationRing (ultrametricIntegralRing433 K')]
    [Finite (ResidueField (ultrametricIntegralRing433 K'))]
    [IsAdicComplete (maximalIdeal (ultrametricIntegralRing433 K')) (ultrametricIntegralRing433 K')]
    [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)]
    [CommRing B] [IsLocalRing B] [Algebra (WittVector p k) B] [TopologicalSpace B]
    [IsTopologicalGroup G] [CharP k p] {T : Finset G} {b d : ℕ}
local notation "K₀" => (WittFiniteSpectralCarrier433 p L E)
local notation "O" => (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E))
local notation "O₁" => (ultrametricIntegralRing433 K')
local notation "P" => MvPowerSeries (Coord T n) W


variable {ζ : E} {M : EntryChart (B := B) p β T b d}
    {F : Fin b → MvPowerSeries (Coord T n) (WittVector p k)}
    {col : Fin b ↪ Coord T n} {j : k →+* L}

theorem point_family (hT : Generates p β T)
    (hW : IsAdic (Ideal.span ({(p:W)} : Set W)))
    (u : (P ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B)
    (he : ∀ x, u (Ideal.Quotient.mk _ x) = M.chart.evaluate x)
    (pt : Point M F col j E ζ)
    (sec : L →+* ResidueField O)
    (hs : (residue O).comp (wittFiniteExtension_integerMap433 p L E) =
      sec.comp WittVector.constantCoeff)
    (f : O →+* O₁) (hf : Function.Injective f) (cf : Continuous f)
    (e : ResidueField O →+* ResidueField O₁)
    (ef : (residue O₁).comp f = e.comp (residue O))
    (π : O₁) (hp : Irreducible π) (hπ : maximalIdeal O₁ = Ideal.span {π})
    (hi : IsAdic (maximalIdeal O₁)) :
    let inc := (wittFiniteExtension_integerMap433 p L E).comp (WittVector.map j)
    ∃ U : G →* GL n O,
      Lifts β (sec.comp j) ((Units.map inc.toMonoidHom).comp (teichDet p β)) U ∧
      ∀ w : ℕ, ∃ d ≥ w, Nonempty (Local.Family π w d
        (Fintype.card {i : Coord T n // i ∉ Set.range col}) (transportRep f U)) := by
  intro inc
  rw [← Nat.card_eq_fintype_card]
  let : DecidableEq (Coord T n) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨_,_,sec',_,_,a,φ,_,_,_,_,_,_,hs',_,_,_,_,_,ha,hz,hm,_,_,_,hev,⟨V⟩⟩ := pt
  have same : sec' = sec := by
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := WittVector.constantCoeff_surjective p x
    exact DFunLike.congr_fun (hs'.symm.trans hs) y
  subst sec'
  let : WithIdeal (WittVector p L) := ⟨Ideal.span ({(p:WittVector p L)} : Set _)⟩
  have cad : IsAdic (Ideal.span ({(p:WittVector p L)} : Set _)) := rfl
  have ci : Continuous inc := (wittFiniteExtension_integerMap_continuous433 p L E cad).comp
    (continuous_wittMap_of_isAdic433 j hW cad)
  have hj : (residue O).comp inc = (sec.comp j).comp WittVector.constantCoeff := by
    dsimp only [inc]
    rw [← RingHom.comp_assoc,hs]
    ext x
    simp
  obtain ⟨U⟩ := extend_chart M F u he (selectedColumnsEquiv433 col) inc ci (sec.comp j)
    hj a ha hz hm φ hev V.lift f hf cf e ef hi
  refine ⟨transportRep φ M.chart.universal,V.lift,?_⟩
  intro w
  have hF := Local.spectral_family U hT hp hπ hi w
  rw [← Nat.card_eq_fintype_card] at hF
  exact hF

#print axioms point_family
end NewProof.Tower
end
