module

public import NewProof.FramedCoordinates
public import NewProof.Framed

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The smoothness and dimension assertion of Theorem 3.1
-/
noncomputable section
namespace NewProof.Framed
open Matrix MvPowerSeries IsLocalRing LiftingCharZero.PadicFixedDeterminant LiftingAudit
open scoped MvPowerSeries.WithPiTopology Topology Padic Classical
set_option maxRecDepth 6600
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 280000
variable {n : Type} [Fintype n] [DecidableEq n]
    {G k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    {l E : Type} [Field l] [Finite l] [CharP l p]
    [Field E] [Algebra (wittBaseField p l) E] [Module.Finite (wittBaseField p l) E]
local notation "W" => WittVector p k
local notation "K₁" => WittFiniteSpectralCarrier433 p l E
local notation "O₁" => ultrametricIntegralRing433 (K₁)
local notation "incl" => wittFiniteExtension_integerMap433 p l E

/-- A lift obtained by specializing the framed ring at a smooth point.
The nonzero minor and the entry chart have the same centre. The count d
is the actual number of free coordinates, and is also the rank of the
differential of their inverse chart. -/
def SmoothFramed (p : ℕ) [Fact p.Prime] (β : G →* GL n k) (f d : ℕ)
    {l : Type} [Field l] [Finite l] [CharP l p] (j : k →+* l)
    {E : Type} [Field E] [Algebra (wittBaseField p l) E] [Module.Finite (wittBaseField p l) E]
    (e : l ≃+* ResidueField (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p l E)))
    (ρ : G →* GL n (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p l E))) : Prop :=
  let W₀ := WittVector p k
  letI : WithIdeal W₀ := ⟨Ideal.span ({(p : W₀)} : Set W₀)⟩
  let K := WittFiniteSpectralCarrier433 p l E
  let O := ultrametricIntegralRing433 K
  let inc := (wittFiniteExtension_integerMap433 p l E).comp (WittVector.map j)
  let ψ := (Units.map inc.toMonoidHom).comp (teichDet p β)
  let i := e.toRingHom.comp j
  ∃ (T : Finset G) (_ : Generates p β T) (B : Type) (_ : CommRing B) (_ : IsLocalRing B)
    (_ : Algebra W₀ B) (_ : TopologicalSpace B) (_ : IsTopologicalRing B)
    (b : ℕ) (M : EntryChart (B:=B) p β T b f)
    (F : Fin b → MvPowerSeries (Coord T n) W₀)
    (u : (MvPowerSeries (Coord T n) W₀ ⧸ Ideal.span (Set.range F)) ≃ₐ[W₀] B)
    (col : Fin b ↪ Coord T n),
    let : DecidableEq (Coord T n) := fun a b => Classical.propDecidable (a = b)
    let υ := {a : Coord T n // a ∉ Set.range col}
    let r := selectedColumnsEquiv433 col
    let F' (a : Fin b) := renameEquiv W₀ r.symm (F a)
    (∀ y, u (Ideal.Quotient.mk _ y) = M.chart.evaluate y) ∧
    Nat.card υ = d ∧
    ∃ (x : (Fin b ⊕ υ) → O) (φ : B →+* O), Continuous φ ∧
      φ.comp (algebraMap W₀ B) = inc ∧
      (residue O).comp φ = i.comp M.chart.residue ∧
      ρ = transportRep φ M.chart.universal ∧
      (∀ a, ‖x a‖ < 1) ∧ (∀ a, eval₂ inc x (F' a) = 0) ∧
      eval₂ inc x (formalSelectedJacobianDet F') ≠ 0 ∧
      (∀ y, φ (M.chart.evaluate y) = eval₂ inc (x ∘ r.symm) y) ∧
      ∃ C : EntryParameters O.subtype β i ψ T υ ρ,
        Module.finrank K (fderiv K C.χ (entries O.subtype T ρ ∘ C.pick)).toLinearMap.range = d ∧
        ∀ᶠ y in 𝓝 (entries O.subtype T ρ ∘ C.pick), C.χ y ∘ C.pick = y ∧
          ∃! τ : G →* GL n O, Lifts β i ψ τ ∧ entries O.subtype T τ = C.χ y

theorem adjoin_root {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (x : F) :
    Algebra.adjoin R ({x - 1} : Set F) = Algebra.adjoin R ({x} : Set F) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact sub_mem (Algebra.subset_adjoin (Set.mem_singleton x)) (one_mem _)
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    have h : x - 1 ∈ Algebra.adjoin R ({x - 1} : Set F) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    simpa using add_mem h (one_mem _)

#print axioms SmoothFramed
#print axioms adjoin_root
end NewProof.Framed
end
