module

public import NewProof.SelmerUnifiedHigh
public import NewProof.SelmerUnifiedBranches
public import NewProof.SelmerUnifiedCohomology
public import NewProof.TemporaryThirdInjection
public import NewProof.TemporaryNumberQuotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Degree-three localization over an actual support

Every local factor occurs exactly once via its genuine embedding and
the corresponding isomorphism onto a decomposition subgroup.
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

theorem high_branches {j : ℕ}
    (C : Unified.Cohomology u l p (ZMod (p^j)) ν)
    (dt : (X).Distinct t) (req : ContainsRequired p U)
    (ω : Q →* (ZMod (p^j))ˣ) (hω : IsLocallyConstant ω) :
    Function.Injective (localization₃ X t π (H).quotient.continuous ω) := by
  let : TopologicalSpace (ZMod (p^j)) := ⊥
  let : DiscreteTopology (ZMod (p^j)) := ⟨rfl⟩
  have e := C.high U req I (branch X t) L (H).place_continuous
    (branches O u l t dt) (primal (unitRep (p^j)) hω) j
    (inferInstanceAs (Finite (ZMod (p^j)))) (killed (p^j))
    (continuousAction (unitRep (p^j)) hω)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact scalar_high L (H).place_continuous ω hω e x (fun i => congrFun hx i)

#print axioms high_branches
end NewProof.Selmer.Unified
