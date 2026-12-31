module

public import NewProof.MovingNumberKummer
public import NewProof.TemporaryCohomology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Number-field arithmetic for §5 from the literature inputs

Every exponent uses the actual global cyclotomic character, its
arithmetic Frobenius values, and the same transported primitive root
in the cyclic formula and the tame generator normalization.
-/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}

open Inertia GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {ζ : AlgebraicClosure K} {ε : Gal(Ω/K) →* (ZMod m)ˣ}
  {inv : Invariants (M.sites Ω) m} [NeZero m]


variable [DecidableEq (Local.Place K)]

theorem data (req : ContainsRequired p Sa) (hz : IsPrimitiveRoot ζ m)
    (norm : M.NormalizedAt p m ζ) (hm : ∃ k, m = p^k)
    (act : ActsOnRoots ε) (lc : IsLocallyConstant ε) (s : (M.sites Ω).Supported Sa ε)
    (br : BrauerLaw (M.sites Ω) ε inv)
    (pt : Temporary.PT.Cohomology (M.sites Ω) Sa ε inv) (cyc : CyclicLaw M p ζ inv) :
    Data (M.sites Ω) Sa ε inv := by
  have geom : Away (M.sites Ω) Sa := away req
  have bd := br.boundary lc
  refine ⟨⟨bd,scalar_facts req hz norm hm act lc cyc,?_⟩,
    pt.duality bd (br.reciprocity geom lc M.cover s),⟨br.input geom lc M.cover⟩⟩
  intro r hr sp
  let := geom.compact r hr
  exact unram_invariant (geom.free r hr) (geom.normal r hr) bd sp

theorem data_low {inv : Invariants (M.sites Ω) p}
    (req : ContainsRequired p Sa) (ζ : AlgebraicClosure K) (hz : IsPrimitiveRoot ζ p)
    (norm : M.NormalizedAt p p ζ) (br : BrauerLaw (M.sites Ω) (lowCharacter K Ω p) inv)
    (pt : Temporary.PT.Cohomology (M.sites Ω) Sa (lowCharacter K Ω p) inv)
    (cyc : CyclicLaw M p ζ inv) :
    Data (M.sites Ω) Sa (lowCharacter K Ω p) inv :=
  data req hz norm ⟨1,(pow_one p).symm⟩ acts_low lc_low (supported_low req) br pt cyc

theorem data_high {r : ℕ} {inv : Invariants (M.sites Ω) (p^r)}
    (req : ContainsRequired p Sa) (ζ : AlgebraicClosure K) (hz : IsPrimitiveRoot ζ (p^r))
    (norm : M.NormalizedAt p (p^r) ζ) (br : BrauerLaw (M.sites Ω) (cycloDigits K Ω p r) inv)
    (pt : Temporary.PT.Cohomology (M.sites Ω) Sa (cycloDigits K Ω p r) inv)
    (cyc : CyclicLaw M p ζ inv) :
    Data (M.sites Ω) Sa (cycloDigits K Ω p r) inv :=
  data req hz norm ⟨r,rfl⟩ (acts_high r) (cyclo_lc r) (supported_high req r) br pt cyc

#print axioms data_low
#print axioms data_high
end NewProof.Moving.Number
