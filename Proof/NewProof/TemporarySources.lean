module

public import NewProof.TemporarySourceBasic
public import NewProof.LocalBase
public import NewProof.StateInduction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Sources for the equal-characteristic induction, on the absolute group

The cyclotomic quotient is the actual joint residual image at exponent r.
The two moving inputs are used at their own exponents. Compact duality is
applied to every elementary coefficient module in the induction.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Local Inertia Moving NumberField
open scoped Classical
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p r h : ℕ} [Fact p.Prime] {ι k E : Type} [Fintype ι] [DecidableEq ι]
    [Field k] [Finite k] [CommGroup E]
    {M : Orientation K} {A : Gal(Ω/K) →* GL ι k} {ε : Gal(Ω/K) →* E}
    {inv : Invariants (M.sites Ω) p}

theorem sources (W : Trunc.Base (M.sites Ω) (quotient A p r) A ε p r h)
    (D : M.Presentations p) (req : ContainsRequired p W.init)
    (hr : 1 ≤ r) (hr₄ : p = 2 → 2 ≤ r)
    (lo : ArithmeticAt (M.sites Ω) (quotient A p r) (low A p r hr) p W.init)
    (hi : ArithmeticAt (M.sites Ω) (quotient A p r) (high A p r) p W.init)
    (loc : ScalarTheory (M.sites Ω) W.init ((low A p r hr).comp (quotient A p r)) inv)
    (du : CompactDuality (M.sites Ω) W.init ((low A p r hr).comp (quotient A p r)) inv) :
    Nonempty (Trunc.Sources W) := by
  obtain ⟨field⟩ := lo.ar W.init (Finset.Subset.refl _)
  have hn (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ W.init)
      (he : quotient A p r ((M.sites Ω).φ b) = 1) :
      ∃ n, placeNorm ((M.sites Ω).prime b) = 1 + p^r*n :=
    M.unity req r b hb ((congrArg (high A p r) he).trans (map_one _))
  refine ⟨low A p r hr,high A p r,inv,lo,hi,?_⟩
  intro V add mod fin a
  apply inputs_basic field.cheb lo.ram placeNorm (Orientation.primeData D req)
      _ _ field.cont field.support loc du a
  · intro b hb he
    obtain ⟨n,e⟩ := hn b hb he
    rw [e,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self,
      zero_pow (by omega : r ≠ 0),zero_mul,add_zero]
  · intro b hb he hp
    obtain ⟨n,e⟩ := hn b hb he
    have e' : p^r = 4 * p^(r-2) := by
      have h₂ : p^2 = 4 := by rw [hp]; decide
      rw [← h₂,← pow_add,Nat.add_sub_of_le (hr₄ hp)]
    rw [e,e',Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,zero_mul,add_zero]

#print axioms sources
end NewProof.Temporary
end
