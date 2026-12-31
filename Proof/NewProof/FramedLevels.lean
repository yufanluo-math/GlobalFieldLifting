module

public import NewProof.FramedOriginal
public import NewProof.FramedPoint

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A single field extension and every sufficiently high cyclotomic level
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open scoped MvPowerSeries.WithPiTopology Topology Classical Padic

variable {p : ℕ} [Fact p.Prime] {k F n : Type} [Field k] [Finite k] [CharP k p]
    [Field F] [CharZero F] [Algebra ℚ_[p] F] [Module.Finite ℚ_[p] F]
    [Fintype n] [DecidableEq n] [Nonempty n]
    [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)]
    {β : LocalGalois F →* GL n k}
local notation "W" => WittVector p k
local notation "D" => Module.finrank ℚ_[p] F

def FieldLevel (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L] [CharP L p]
    (r : ℕ) (E : Type) [Field E] [Algebra (wittBaseField p L) E] (ζ : E) : Prop :=
  IsPrimitiveRoot ζ (p^r) ∧
    letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
    integralClosure (WittVector p L) E = Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E)

theorem field_level (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L] [CharP L p]
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p L) E)
      (_ : Module.Finite (wittBaseField p L) E) (ζ : E), FieldLevel p L r E ζ := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  obtain ⟨E,ef,ec,ea,em,π,hz,hg⟩ := exists_actual_witt_cyclotomic_field433 p L s
  refine ⟨E,ef,ec,ea,em,π+1,hz,?_⟩
  let : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
  change integralClosure (WittVector p L) E =
    Algebra.adjoin (WittVector p L) ({π+1-1} : Set E)
  rw [add_sub_cancel_right]
  exact hg

def AllHigh {T : Finset (LocalGalois F)} {B : Type} [CommRing B] [IsLocalRing B]
    [Algebra (WittVector p k) B] [TopologicalSpace B] {b : ℕ}
    (M : EntryChart (B := B) p β T b D) (f : Fin b → MvPowerSeries (Coord T n) W)
    (col : Fin b ↪ Coord T n) {l : Type} [Field l] (j : k →+* l) : Prop :=
  ∀ (L : Type) [Field L] [Finite L] [CharP L p] (a : l →+* L),
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
      ∀ (E : Type) [Field E] [CharZero E] [Algebra (wittBaseField p L) E]
        [Module.Finite (wittBaseField p L) E] (ζ : E), FieldLevel p L r E ζ →
          Point M f col (a.comp j) E ζ

private theorem card_transport {I : Type} {a b : Fintype I} {d : ℕ}
    (h : @Fintype.card I a = d) : @Fintype.card I b = d := by
  rw [Subsingleton.elim b a]
  exact h

theorem all_high (splitting : FiniteSplitting) (mats : Matsumura212) (bip : BIP)
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) (cβ : IsLocallyConstant β) :
    ∃ (T : Finset (LocalGalois F)) (_ : Generates p β T)
      (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra W B)
      (_ : TopologicalSpace B) (_ : IsTopologicalRing B) (b : ℕ)
      (M : EntryChart (B := B) p β T b D) (f : Fin b → MvPowerSeries (Coord T n) W)
      (u : (MvPowerSeries (Coord T n) W ⧸ Ideal.span (Set.range f)) ≃ₐ[W] B)
      (col : Fin b ↪ Coord T n) (l : Type) (_ : Field l) (_ : Finite l) (j : k →+* l),
      (∀ z, u (Ideal.Quotient.mk _ z) = M.chart.evaluate z) ∧
      Fintype.card {i : Coord T n // i ∉ Set.range col} =
        (Fintype.card n ^ 2 - 1) * (D + 1) ∧ AllHigh M f col j := by
  obtain ⟨T,hT,B,br,bl,ba,bt,btop,b,⟨M⟩⟩ := original_chart splitting mats bip hW cβ
  obtain ⟨f,u,col,l,lf,lfn,j,he,hd,hh⟩ := chartSpectralPoints_atAllHighLevels M.chart hW
  refine ⟨T,hT,B,br,bl,ba,bt,btop,b,M,f,u,col,l,lf,lfn,j,he,?_,?_⟩
  · exact card_transport hd
  intro L _ _ _ a
  obtain ⟨N,hN⟩ := hh L a
  refine ⟨N+1,by omega,?_⟩
  intro r hr E _ _ _ _ ζ hz
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  exact point_of_spectral M hW f u he col (a.comp j) E ζ hz.1 (hN s (by omega) E ζ hz.1 hz.2)

#print axioms all_high
#print axioms field_level
end NewProof.Framed
