module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import BufferedIntegralFamilyImage433
public import UniformWindowDiscrepancy433
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section


noncomputable section
namespace LiftingAudit
open GroundTheory.ProfCoh Matrix
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 900000

variable {O G I J : Type} [CommRing O] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype I] [DecidableEq I] (π : O) (a r : ℕ) (hr : r ≤ a)
local notation "low" => PrincipalAdicQuotient π r
local notation "high" => PrincipalAdicQuotient π (a+r)
local notation "lev" => principalIntegralMatrixLevel433 (ι:=I) π (a+r)
local notation "red" => GeneralLinearGroup.map (n:=I) (principalAdicReduce π (Nat.le_add_left r a))
local notation "T" => principalTraceZero I low
local notation "E" => principalTraceZeroExp (ι:=I) π a r hr
local notation "ex" x:arg => (E) (Multiplicative.ofAdd x)
local notation "act" σ:arg => traceZeroRep ((red).comp ((lev).comp σ))

/-- A stationary generator calculation on the framed quotient propagates
to the original local group. The common kernel is retained explicitly. -/
theorem generatorValuesOfAnIntegralFamilyDetermineTheActualBufferedWindowOnTheWholeLocalGroup433
    (X : Set (G →* GL I O)) (Z : Set (G → T)) (K : Subgroup G) (points : J → G)
    (generate : (Subgroup.closure (Set.range points ∪ (K : Set G))).topologicalClosure = ⊤)
    (lc : ∀ σ∈X, IsLocallyConstant ((lev).comp σ))
    (triv : ∀ σ∈X, ∀ g∈K, (lev) (σ g)=1)
    (locZ : ∀ z∈Z, IsLocallyConstant z) (zeroK : ∀ z∈Z, ∀ g∈K, z g=0)
    (cross : ∀ σ∈X, ∀ z∈Z, ∀ g t, z (g*t)=z g+(act σ).ρ g (z t))
    (atGenerators : ∀ σ∈X, ∀ z∈Z, ∃ τ∈X, ∀ j,
      ex (z (points j))*(lev) (σ (points j))=(lev) (τ (points j))) :
    bufferedIntegralRealizes433 π X a r hr Z := by
  intro σ hσ z hz
  obtain ⟨τ,hτ,atPoints⟩ := atGenerators σ hσ z hz
  let P := (lev).comp σ
  let Q := (lev).comp τ
  have one : z 1=0 := by
    have t := cross σ hσ z hz 1 1
    rw [one_mul,map_one] at t
    change z 1 = z 1 + z 1 at t
    exact add_left_cancel (t.symm.trans (add_zero _).symm)
  have commute (g : G) (x : T) : P g * ex x = ex ((act σ).ρ g x) * P g :=
    principalMatrixExp_conjugation π a r hr (P g) x.val
  let twist : G →* GL I high :=
    { toFun := fun g => ex (z g) * P g
      map_one' := by rw [one,show ex (0 : T) = 1 from map_one (E),map_one,mul_one]
      map_mul' := by
        intro g t
        rw [cross σ hσ z hz,map_mul P]
        change (E) (Multiplicative.ofAdd (z g) * Multiplicative.ofAdd ((act σ).ρ g (z t))) * _ = _
        rw [map_mul,mul_assoc,mul_assoc,← mul_assoc (P g),commute]
        simp only [mul_assoc] }
  let : TopologicalSpace (GL I high) := ⊥
  let : DiscreteTopology (GL I high) := ⟨rfl⟩
  have cl : IsClosed ((twist.eqLocus Q) : Set G) := isClosed_eq
    (((locZ z hz).comp (fun x : T => ex x)).mul (lc σ hσ)).continuous (lc τ hτ).continuous
  have subset : Set.range points ∪ (K : Set G) ⊆ twist.eqLocus Q := by
    rintro g (⟨j,rfl⟩|hg)
    · exact atPoints j
    · change ex (z g)*(lev) (σ g)=(lev) (τ g)
      rw [zeroK z hz g hg,triv σ hσ g hg,triv τ hτ g hg,show ex (0:T)=1 from map_one (E),mul_one]
  have eq : (⊤ : Subgroup G) ≤ twist.eqLocus Q := generate ▸
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr subset) cl
  exact ⟨τ,hτ,fun g => eq (show g ∈ (⊤ : Subgroup G) from trivial)⟩
#print axioms generatorValuesOfAnIntegralFamilyDetermineTheActualBufferedWindowOnTheWholeLocalGroup433
end LiftingAudit
