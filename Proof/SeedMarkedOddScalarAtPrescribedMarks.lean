module

public import SeedKummerPrescribedTameMark
public import SeedMarkedLocalScalarEvaluation
public import SeedMarkedDeterminantChange
public import LocalDegreeOneSquareCardinality

@[expose] public section


/-! Use the exact Frobenius and tame inertia marks in the local scalar cup
formula. The normalized Kummer computation transfers to the prescribed
marks whenever both diagonal cup terms vanish. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2400000
set_option quotPrecheck false
set_option hygiene false

section ChangeOfMarks

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (n : ℕ) [NeZero n]

local notation "S" => zmodRep.{0} G n

theorem seedScalarDeterminant_change_marks
    [Finite (cohomology (S) 1)] (hn : n ≠ 1)
    (hcard : Nat.card (cohomology (S) 1) = Nat.card (S) * Nat.card (S))
    (φ φ' τ τ' : G) (u t z w : cocycles (S) 1)
    (huφ : zmodCocycleHom u φ = 1) (huφ' : zmodCocycleHom u φ' = 1)
    (huτ : zmodCocycleHom u τ = 0) (huτ' : zmodCocycleHom u τ' = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1)
    (htτ' : zmodCocycleHom t τ' = 1) :
    zmodCocycleHom z φ' * zmodCocycleHom w τ' - zmodCocycleHom z τ' * zmodCocycleHom w φ' =
      zmodCocycleHom z φ * zmodCocycleHom w τ - zmodCocycleHom z τ * zmodCocycleHom w φ := by
  let down : (S) →+ ZMod n :=
    { toFun := fun x => x.down
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let β : (S) →+ (S) →+ ZMod n :=
    { toFun := fun a => (AddMonoidHom.mulLeft (down a)).comp down
      map_zero' := by ext c; exact zero_mul _
      map_add' := by intro a b; ext c; exact add_mul _ _ _ }
  let hTriv (g : G) (a : S) : (S).ρ g a = a := rfl
  have hAnn : ∀ a : (S), n • a = 0 := nsmul_zmodRep_eq_zero G n
  exact seedMarkedDeterminant_change_marks (A := (S)) (B := (S))
    hn hTriv hAnn hTriv hAnn hcard hcard β φ φ' τ τ' u t huφ huφ' huτ huτ' htφ htτ htτ' z w

end ChangeOfMarks

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (n : ℕ+) (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n)
  (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)

local notation "G" => Gal(Ω / K)
local notation "S" => zmodRep.{0} (G) n
local notation "ζ" => seedMarkedRoot n e

theorem seedMarkedScalarFormula_at_prescribed_marks
    (hnOne : (n : ℕ) ≠ 1) (hunit : IsUnit ((n : ℕ) : 𝒪[K]))
    (a : 𝒪[K]) (ha : Irreducible a) (γ : Ωˣ)
    (hγ : (γ : Ω) ^ (n : ℕ) = algebraMap K Ω (a : K))
    (φ' τ' : G) (hφ' : unramifiedDegree K Ω φ' = Multiplicative.ofAdd 1)
    (hτ' : τ' ∈ inertiaGroup K Ω) (hMark : τ' (γ : Ω) = ((ζ : Ωˣ) : Ω) * γ)
    (htt : let c := seedKummerScalarCocycle n e a γ hγ hnorm
      markedScalarCup n (cohomologyπ (S) 1 c) (cohomologyπ (S) 1 c) = 0)
    (huu : let c : cocycles (S) 1 := seedUnramifiedScalarCocycle n
      markedScalarCup n (cohomologyπ (S) 1 c) (cohomologyπ (S) 1 c) = 0)
    (z w : cocycles (S) 1) :
    markedLocalBrauerPairing n (ζ) (seedMarkedRoot_pow n e) (seedMarkedRoot_fixed n e hnorm)
      (cohomologyπ (S) 1 z) (cohomologyπ (S) 1 w) =
        zmodToQZ n (zmodCocycleHom z φ' * zmodCocycleHom w τ' - zmodCocycleHom z τ' * zmodCocycleHom w φ') := by
  obtain ⟨φ, τ, hφ, hτ, htφ, htτ⟩ := exists_seedKummerCharacter_marks n e a γ hγ hnorm ha
  let t := seedKummerScalarCocycle n e a γ hγ hnorm
  let u : cocycles (S) 1 := seedUnramifiedScalarCocycle n
  let a' := Units.mk0 (a : K) (coe_ne_zero_of_irreducible ha)
  have ha' : ord (a' : K) = 1 := ord_uniformizer ha
  have htφ₀ : zmodCocycleHom t φ = 0 := (seedKummerScalarCocycle_value n e a γ hγ hnorm φ).trans htφ
  have htτ₀ : zmodCocycleHom t τ = 1 := (seedKummerScalarCocycle_value n e a γ hγ hnorm τ).trans htτ
  have htτ' : zmodCocycleHom t τ' = 1 :=
    seedKummerScalarCocycle_prescribed_tame_mark n e a γ hγ hnorm τ' hMark
  have huφ : zmodCocycleHom u φ = 1 := seedUnramifiedScalarCocycle_frobenius n φ hφ
  have huφ' : zmodCocycleHom u φ' = 1 := seedUnramifiedScalarCocycle_frobenius n φ' hφ'
  have huτ : zmodCocycleHom u τ = 0 := seedUnramifiedScalarCocycle_inertia n τ hτ
  have huτ' : zmodCocycleHom u τ' = 0 := seedUnramifiedScalarCocycle_inertia n τ' hτ'
  have hn : ((n : ℕ) : K) ≠ 0 := by
    simpa only [map_natCast] using (hunit.map (𝒪[K]).subtype).ne_zero
  have hc : Nat.card (S) = (n : ℕ) := by
    change Nat.card (ULift.{0} (ZMod n)) = (n : ℕ)
    rw [Nat.card_congr (Equiv.ulift : ULift.{0} (ZMod n) ≃ ZMod n), Nat.card_zmod]
  have hcK : (Nat.card (S) : K) ≠ 0 := by rw [hc]; exact hn
  have hcu : IsUnit (Nat.card (S) : 𝒪[K]) := by rw [hc]; exact hunit
  let : Finite (cohomology (S) 1) := finite_cohomology_localField (S) hcK 1
  have hcard : Nat.card (cohomology (S) 1) = Nat.card (S) * Nat.card (S) :=
    localDegreeOne_card_square_of_unitOrder (S) hn (nsmul_zmodRep_eq_zero (G) n)
      hcu (fun _ _ => rfl) hnorm
  have hcups := markedLocalBrauerPairing_on_cocycle_values n (ζ) (seedMarkedRoot_pow n e)
    (seedMarkedRoot_fixed n e hnorm) hcard φ τ t u z w huφ huτ htφ₀ htτ₀
    γ a' ha' hγ (fun g => by
      rw [seedKummerScalarCocycle_value]
      exact seedKummerCharacter_action n e a γ hγ hnorm g)
    (fun g hg => seedUnramifiedScalarCocycle_frobenius n g hg) htt huu
  have hdet := seedScalarDeterminant_change_marks (n : ℕ) hnOne
    hcard φ φ' τ τ' u t z w huφ huφ' huτ huτ' htφ₀ htτ₀ htτ'
  exact hcups.trans (congrArg (zmodToQZ n) hdet.symm)

theorem seedMarkedOddScalarFormula_at_prescribed_marks [Fact (Nat.Prime (n : ℕ))]
    (hodd : (2 : ZMod n) ≠ 0) (hunit : IsUnit ((n : ℕ) : 𝒪[K]))
    (a : 𝒪[K]) (ha : Irreducible a) (γ : Ωˣ)
    (hγ : (γ : Ω) ^ (n : ℕ) = algebraMap K Ω (a : K))
    (φ' τ' : G) (hφ' : unramifiedDegree K Ω φ' = Multiplicative.ofAdd 1)
    (hτ' : τ' ∈ inertiaGroup K Ω) (hMark : τ' (γ : Ω) = ((ζ : Ωˣ) : Ω) * γ)
    (z w : cocycles (S) 1) :
    markedLocalBrauerPairing n (ζ) (seedMarkedRoot_pow n e) (seedMarkedRoot_fixed n e hnorm)
      (cohomologyπ (S) 1 z) (cohomologyπ (S) 1 w) =
        zmodToQZ n (zmodCocycleHom z φ' * zmodCocycleHom w τ' - zmodCocycleHom z τ' * zmodCocycleHom w φ') :=
  seedMarkedScalarFormula_at_prescribed_marks n e hnorm (Fact.out : Nat.Prime (n : ℕ)).ne_one
    hunit a ha γ hγ φ' τ' hφ' hτ' hMark (markedCharacter_cup_square_odd hodd _)
    (markedCharacter_cup_square_odd hodd _) z w

#print axioms seedScalarDeterminant_change_marks
#print axioms seedMarkedScalarFormula_at_prescribed_marks
#print axioms seedMarkedOddScalarFormula_at_prescribed_marks

end LiftingAudit
