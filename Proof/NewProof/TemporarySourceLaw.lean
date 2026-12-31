module

public import NewProof.TemporarySources
public import NewProof.MovingNumberArithmetic
public import NewProof.TowerStart

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Arithmetic source law on the absolute Galois group

Only the scalar and global duality statements of Moving.Number.Data are
needed at the first and the high cyclotomic heights. In particular these
statements concern the actual cyclotomic character, for every starting
set containing the required places.
-/
noncomputable section
namespace NewProof.Temporary
open Local Moving.Number NumberField
open scoped Classical
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p : ℕ} [Fact p.Prime] {M : Orientation K}

def LowData (M : Orientation K) (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ S : Finset (Local.Place K), ContainsRequired p S →
    ∃ inv, Moving.Number.Data (M.sites Ω) S (lowCharacter K Ω p) inv

def HighData (M : Orientation K) (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ S : Finset (Local.Place K), ContainsRequired p S → ∀ r : ℕ, 3 ≤ r →
    ∃ inv, Moving.Number.Data (M.sites Ω) S (cycloDigits K Ω p r) inv

theorem sourceLaw (D : M.Presentations p) (cheb : Chebotarev (M.sites Ω))
    (lo : LowData M Ω p) (hi : HighData M Ω p) :
    NewProof.Number.SourceLaw M Ω p := by
  intro I k _ _ _ _ _ A r h hr E _ _ ε W req
  obtain ⟨inv,ld⟩ := lo W.init req
  obtain ⟨inv',hd⟩ := hi W.init req r hr
  have h4 : p = 2 → 2 ≤ r := fun _ => by omega
  refine sources (inv := inv) W D req W.pos h4
    (arithmetic_low D req cheb ld (Finset.Subset.refl _) A W.residual W.ram W.pos h4)
    (arithmetic_high D req cheb hd (Finset.Subset.refl _) A W.residual W.ram h4) ?_ ?_
  · rw [low_comp_eq]
    exact ld.scalar
  · rw [low_comp_eq]
    exact ld.compact

theorem mixed_inputs (D : M.Presentations p) (cheb : Chebotarev (M.sites Ω))
    (lo : LowData M Ω p) {S : Finset (Local.Place K)} (req : ContainsRequired p S) :
    (∃ inv, Literature (M.sites Ω) S (cycloDigits K Ω p 2) (nu p) inv) ∧
      Mixed.AtQuotients (M.sites Ω) S (cycloDigits K Ω p 2) p := by
  obtain ⟨inv,ld⟩ := lo S req
  refine ⟨⟨inv,?_⟩,at_quotients D req cheb ld⟩
  constructor <;> rw [← low_eq]
  · exact ld.scalar
  · exact ld.compact

#print axioms sourceLaw
#print axioms mixed_inputs
end NewProof.Temporary
end
