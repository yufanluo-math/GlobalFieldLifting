module

public import NewProof.TemporarySourceLaw
public import NewProof.MovingNumberLiterature

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The arithmetic inputs common to §§5, 6, 8

At a given exponent the same choice of scalar invariants is used for
the cyclic formula, the Brauer reciprocity law, and compact duality
at every finite support. Tame generators use the image of the global
root at the actual embedding specifying the branch.
-/
noncomputable section
namespace NewProof.Temporary
open Local Moving.Number NumberField
open scoped Classical
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p m : ℕ} [Fact p.Prime] {M : Orientation K}

def AtExponent [NeZero m] (M : Orientation K) (p : ℕ)
    (ε : Gal(Ω/K) →* (ZMod m)ˣ) (ζ : AlgebraicClosure K) : Prop :=
  ∃ inv, BrauerLaw (M.sites Ω) ε inv ∧ CyclicLaw M p ζ inv ∧
    ∀ S : Finset (Local.Place K), ContainsRequired p S → PT.Cohomology (M.sites Ω) S ε inv

structure NumberLaws (M : Orientation K) (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] : Prop where
  first : ∃ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ p ∧ M.NormalizedAt p p ζ ∧
    AtExponent M p (lowCharacter K Ω p) ζ
  higher : ∀ r : ℕ, 3 ≤ r → ∃ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ (p^r) ∧
    M.NormalizedAt p (p^r) ζ ∧ AtExponent M p (cycloDigits K Ω p r) ζ

theorem NumberLaws.low (D : NumberLaws M Ω p) : LowData M Ω p := by
  obtain ⟨ζ,hζ,hn,inv,br,cyc,pt⟩ := D.first
  exact fun S req => ⟨inv,data_low req ζ hζ hn br (pt S req) cyc⟩

theorem NumberLaws.high (D : NumberLaws M Ω p) : HighData M Ω p := by
  intro S req r hr
  obtain ⟨ζ,hζ,hn,inv,br,cyc,pt⟩ := D.higher r hr
  exact ⟨inv,data_high req ζ hζ hn br (pt S req) cyc⟩

theorem NumberLaws.sources (D : NumberLaws M Ω p)
    (tame : M.Presentations p) (cheb : Chebotarev (M.sites Ω)) :
    NewProof.Number.SourceLaw M Ω p := sourceLaw tame cheb D.low D.high

#print axioms NumberLaws.low
#print axioms NumberLaws.high
#print axioms NumberLaws.sources
end NewProof.Temporary
end
