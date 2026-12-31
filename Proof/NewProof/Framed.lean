module

public import NewProof.FramedLevels
public import NewProof.FramedProper

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The transverse local lifting theorem, §3.1

The three inputs are the stated finite splitting-field theorem,
the complete-intersection criterion and BIP. The ring, tuple,
Jacobian column selection and residue extension are chosen once.
-/
noncomputable section
namespace NewProof.Framed
open Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open scoped Classical Padic

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

theorem transverse (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F]
    [Algebra ℚ_[p] F] [Module.Finite ℚ_[p] F]
    (k : Type) [Field k] [Finite k] [CharP k p]
    (splitting : FiniteSplitting) (mats : Matsumura212) (bip : BIP)
    (β : LocalGalois F →* GL n k) (cβ : IsLocallyConstant β) :
    let W₀ := WittVector p k
    letI : WithIdeal W₀ := ⟨Ideal.span ({(p : W₀)} : Set W₀)⟩
    ∃ (T : Finset (LocalGalois F)) (_ : Generates p β T)
      (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra W₀ B)
      (_ : TopologicalSpace B) (_ : IsTopologicalRing B) (b : ℕ)
      (M : EntryChart (B := B) p β T b (Module.finrank ℚ_[p] F))
      (f : Fin b → MvPowerSeries (Coord T n) W₀)
      (u : (MvPowerSeries (Coord T n) W₀ ⧸ Ideal.span (Set.range f)) ≃ₐ[W₀] B)
      (col : Fin b ↪ Coord T n) (l : Type) (_ : Field l) (_ : Finite l)
      (_ : CharP l p) (j : k →+* l),
      (∀ z, u (Ideal.Quotient.mk _ z) = M.chart.evaluate z) ∧
      Fintype.card {i : Coord T n // i ∉ Set.range col} =
        (Fintype.card n ^ 2 - 1) * (Module.finrank ℚ_[p] F + 1) ∧
      AllHigh M f col j ∧
      ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
        ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p l) E)
          (_ : Module.Finite (wittBaseField p l) E) (ζ : E),
          FieldLevel p l r E ζ ∧ Point M f col j E ζ := by
  let W₀ := WittVector p k
  let : WithIdeal W₀ := ⟨Ideal.span ({(p : W₀)} : Set W₀)⟩
  have hW : IsAdic (Ideal.span ({(p : W₀)} : Set W₀)) := rfl
  obtain ⟨T,hT,B,br,bl,ba,bt,btop,b,M,f,u,col,l,lf,lfn,j,he,hd,h⟩ :=
    all_high splitting mats bip hW cβ
  let cl : CharP l p := charP_of_injective_ringHom j.injective p
  obtain ⟨r₀,hr₀,hlev⟩ := h l (RingHom.id l)
  refine ⟨T,hT,B,br,bl,ba,bt,btop,b,M,f,u,col,l,lf,lfn,cl,j,he,hd,h,r₀,hr₀,?_⟩
  intro r hr
  obtain ⟨E,ef,ec,ea,em,ζ,hζ⟩ := field_level p l (hr₀.trans hr)
  exact ⟨E,ef,ec,ea,em,ζ,hζ,hlev r hr E ζ hζ⟩

#print axioms transverse
end NewProof.Framed
