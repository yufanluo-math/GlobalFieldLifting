module

public import NewProof.SelmerUnifiedLocalValue

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Identity of the two compact trace pairings

This compares the traced cup for any choice of the scalar cochain
extension and global primitive with the ordinary Lim pairing. The
compact degree-two class and the dual degree-one class are unchanged.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open scoped Classical
variable (O : Orientation K)
local notation "X" => O.sites Ω

open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Moving.Number
variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (ν : BrauerInvariant K) {I : Type} [Fintype I] (t : I → Branch K Ω)
local notation "Y" => places u l
local notation "U" => Inertia.places (O.sites Ω) t
local notation "Q" => Places.group (places u l) (Inertia.places (O.sites Ω) t)
local notation "π" => Places.proj (places u l) (Inertia.places (O.sites Ω) t)
local notation "H" => number_quotient O u l (Inertia.places (O.sites Ω) t)
local notation "L" => placeMap (O.sites Ω) t (Places.proj (places u l) (Inertia.places (O.sites Ω) t))

variable (dt : (O.sites Ω).Distinct t) (req : ContainsRequired p (Inertia.places (O.sites Ω) t))
  {Γ M : Type} [Group Γ] {j : ℕ} [AddCommGroup M] [Module (ZMod (p^j)) M] [Finite M]
  [TopologicalSpace M] [DiscreteTopology M]
  {σ : (places u l).group (Inertia.places (O.sites Ω) t) →* Γ}
  (ρ : Γ →* (M ≃ₗ[ZMod (p^j)] M)) (χ : Γ →* (ZMod (p^j))ˣ) (lc : IsLocallyConstant σ)
  (eq : ∀ g, (χ (σ g)).val = PadicInt.toZModPow j (quotientCyclo u l req g).val)
  {ζ : Ω} (hz : IsPrimitiveRoot ζ (p^j))
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod (p^j)) M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "A" => ZMod (p^j)
local notation "ω" => MonoidHom.comp χ (MonoidHom.comp σ
  (Places.proj (places u l) (Inertia.places (O.sites Ω) t)))
local notation "T₀" => primal ρ lc
local notation "D₀" => cartier σ ρ χ lc
local notation "E₀" => twistedDual ρ χ lc (quotientCyclo u l req) eq
local notation "P₀" => branches O u l t dt
local notation "Z" => ordinaryZ (number_quotient O u l (Inertia.places (O.sites Ω) t)) ρ lc
variable (act : ActsOnRoots (χ.comp (σ.comp ((places u l).proj (Inertia.places (O.sites Ω) t)))))
open GroundTheory.ProfCoh
local notation "J₀" => invariants O act hz ν

theorem trace_identity
    (W : LimPair u l ν L (H).place_continuous P₀ T₀ D₀ (continuousAction ρ lc) E₀ hz)
    (T : TraceInputs X ω (extended J₀) t) (z : Z) (y : (D₀).cycles) :
    QZ.toAddCircle ((H).transpose (ρ := ρ) lc T ((D₀).cl y) ((diff H ρ lc).range.mkQ z)) =
      W.pair ((diff H ρ lc).range.mkQ z) ((D₀).cl y) := by
  let c := tracedCup H lc z y
  obtain ⟨a,ha⟩ := (show Cone₃ X ω t c.val.1 c.val.2 from c.property).fills T.injection
  obtain ⟨b,hb,d,db⟩ := descend_fill H lc z y ha
  have vals := local_value O u l t dt req ρ χ lc eq hz act z y ha d
  have fill := circle_fill O u l t req ρ χ lc eq z y hb db
  have hw := W.trace ((H).normalization lc z) y (fun g h => embed (p^j) (b g h)) fill (by
    intro i
    rw [vals i]
    exact LocalRoot.closed _ _)
  rw [traced_formula H lc J₀ T z y ha]
  refine Eq.trans ?_ (hw.symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [vals i]
    exact invariants_eq O act hz ν (t i) _
  · exact congrArg (fun x => W.pair x ((D₀).cl y)) ((H).normalization_cl lc z)

#print axioms trace_identity
end NewProof.Selmer.Unified
