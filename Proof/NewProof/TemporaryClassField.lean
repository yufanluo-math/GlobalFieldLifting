module

public import NewProof.TemporaryNumberLaws

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A single arithmetic input for all choices of primitive roots

Each finite coefficient height uses its own actual action on roots of
unity. The first height is stated with modulus p itself.
-/
noncomputable section
namespace NewProof.Temporary
open Local Moving.Number NumberField
open scoped Classical
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p : ℕ} [Fact p.Prime] {M : Orientation K}

def ClassFieldLaws (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (M : Orientation K) (m : ℕ) [NeZero m] (ε : Gal(Ω/K) →* (ZMod m)ˣ)
    (ζ : AlgebraicClosure K), (∃ r : ℕ, 0 < r ∧ m = p^r) →
    IsLocallyConstant ε → ActsOnRoots ε → IsPrimitiveRoot ζ m → AtExponent M p ε ζ

theorem ClassFieldLaws.numberLaws (H : ClassFieldLaws K Ω p)
    {ζ : ℕ → AlgebraicClosure K} (hz : ∀ r, IsPrimitiveRoot (ζ r) (p^r))
    (norm : ∀ r, M.NormalizedAt p (p^r) (ζ r)) :
    NumberLaws M Ω p := by
  constructor
  · have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using hz 1
    have hn : M.NormalizedAt p p (ζ 1) := by simpa only [pow_one] using norm 1
    exact ⟨ζ 1,hζ,hn,H M p _ (ζ 1) ⟨1,Nat.zero_lt_one,(pow_one p).symm⟩ lc_low acts_low hζ⟩
  · intro r hr
    exact ⟨ζ r,hz r,norm r,H M _ _ (ζ r) ⟨r,by omega,rfl⟩
      (cyclo_lc r) (acts_high r) (hz r)⟩

#print axioms ClassFieldLaws.numberLaws
end NewProof.Temporary
end
