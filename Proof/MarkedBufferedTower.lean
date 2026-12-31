module

public import BufferedRepresentationLimit

@[expose] public section


/-! Assemble the supplied one-step marked lifts into the fixed-support
conclusion, including local reductions of the original full families. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (loc : ∀ v, L v →* G) (family : ∀ v, Set (L v →* GL ι R))
  (δ : G →* Rˣ)

def isMarkedBufferedLayer (h : ℕ) (P : G →* GL ι (R ⧸ I ^ h)) : Prop :=
  IsLocallyConstant (P : G → GL ι (R ⧸ I ^ h)) ∧
    (∀ g, GeneralLinearGroup.det (P g) = Units.map (Ideal.Quotient.mk (I ^ h)) (δ g)) ∧
    ∀ v, ∃ σ ∈ family v, ∀ x, P (loc v x) = GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ h)) (σ x)

abbrev MarkedBufferedLayer (h : ℕ) := {P // isMarkedBufferedLayer I loc family δ h P}

variable (N b : ℕ)

local notation "Layer" => MarkedBufferedLayer I loc family δ

/-- Consecutive marked representations agreeing after truncation by the
fixed buffer suffice for a continuous lift on the original group. -/
theorem exists_markedBufferedAdicRepresentation [TopologicalSpace R] (hI : IsAdic I)
    (seed : Layer (N + 0))
    (step : ∀ s (P : Layer (N + s)), ∃ Q : Layer (N + (s + 1)),
      ∀ m (hm : m + b ≤ N + s) (g : G),
        GeneralLinearGroup.map (Ideal.Quotient.factorPow I (show m ≤ N + (s + 1) by omega)) (Q.val g) =
        GeneralLinearGroup.map (Ideal.Quotient.factorPow I (show m ≤ N + s by omega)) (P.val g)) :
    ∃ ρ : G →* GL ι R, Continuous ρ ∧
      (∀ g, GeneralLinearGroup.det (ρ g) = δ g) ∧
      (∀ m (hm : m + b ≤ N) (g : G), GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ m)) (ρ g) =
        GeneralLinearGroup.map (Ideal.Quotient.factorPow I (show m ≤ N + 0 by omega)) (seed.val g)) ∧
      ∀ v m, ∃ σ ∈ family v, ∀ x,
        GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ m)) (ρ (loc v x)) =
          GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ m)) (σ x) := by
  choose next hnext using step
  let P : ∀ s, Layer (N + s) := fun s => Nat.rec seed (fun j state => next j state) s
  let tower : ∀ s, G →* GL ι (R ⧸ I ^ (N + s)) := fun s => (P s).val
  have htower (s m : ℕ) (hm : m + b ≤ N + s) :
      bufferedReduction I N tower (s + 1) m (by omega) = bufferedReduction I N tower s m (by omega) :=
    MonoidHom.ext (hnext s (P s) m hm)
  let ρ := bufferedAdicRepresentation I N b tower htower
  refine ⟨ρ, bufferedAdicRepresentation_continuous I N b tower htower hI (fun s => (P s).prop.1),
    fun g => bufferedAdicRepresentation_det I N b tower htower δ g (fun s => (P s).prop.2.1 g), ?_, ?_⟩
  · intro m hm g
    exact bufferedAdicRepresentation_reduce I N b tower htower 0 m (by omega) g
  · intro v m
    let s := m + b - N
    have hs : m + b ≤ N + s := by dsimp [s]; omega
    obtain ⟨σ, hσ, hPσ⟩ := (P s).prop.2.2 v
    refine ⟨σ, hσ, fun x => ?_⟩
    rw [bufferedAdicRepresentation_reduce I N b tower htower s m hs]
    change GeneralLinearGroup.map (Ideal.Quotient.factorPow I (show m ≤ N + s by omega))
      ((P s).val (loc v x)) = _
    rw [hPσ]
    rfl

#print axioms exists_markedBufferedAdicRepresentation

end LiftingAudit
