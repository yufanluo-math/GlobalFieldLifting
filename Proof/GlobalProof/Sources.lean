module

public import GlobalProof.Moving
public import NewProof.TemporarySources

@[expose] public section


/-!
# Moving classes and compact duality at the initial support
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local NewProof.Inertia NewProof.Moving NewProof.Moving.Number NewProof.Temporary
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
section
variable {p r h : ℕ} [Fact p.Prime] {ι k E : Type} [Fintype ι] [DecidableEq ι]
    [Field k] [Finite k] [CommGroup E]
    {M : Frame K} {A : Gal(AlgebraicClosure K/K) →* GL ι k} {ε : Gal(AlgebraicClosure K/K) →* E}
    {inv : Invariants M.sites p}

theorem sources (W : Trunc.Base M.sites (quotient A p r) A ε p r h)
    (c : Cross K p)
    (hr : 1 ≤ r) (hr₄ : p = 2 → 2 ≤ r)
    (lo : ArithmeticAt M.sites (quotient A p r) (low A p r hr) p W.init)
    (hi : ArithmeticAt M.sites (quotient A p r) (high A p r) p W.init)
    (loc : ScalarTheory M.sites W.init ((low A p r hr).comp (quotient A p r)) inv)
    (du : CompactDuality M.sites W.init ((low A p r hr).comp (quotient A p r)) inv) :
    Nonempty (Trunc.Sources W) := by
  obtain ⟨field⟩ := lo.ar W.init (Finset.Subset.refl _)
  have hn (b : GlobalProof.FF.Branch K) (_hb : M.sites.prime b ∉ W.init)
      (he : quotient A p r (M.sites.φ b) = 1) :
      ∃ n, norm (M.sites.prime b) = 1 + p^r*n :=
    M.unity c r b ((congrArg (high A p r) he).trans (map_one _))
  refine ⟨low A p r hr,high A p r,inv,lo,hi,?_⟩
  intro V add mod fin a
  apply inputs_basic field.cheb lo.ram norm (fun b _ => M.primeData b c)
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
end

variable {p : ℕ} [Fact p.Prime] {M : Frame K}

def SourceLaw (M : Frame K)
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (I k : Type) [Fintype I] [DecidableEq I] [Field k] [Finite k] [CharP k p]
    (ρ : Gal(Ω/K) →* GL I k) (r h : ℕ) (_ : 3 ≤ r)
    (E : Type) [CommGroup E] [Finite E] (χ : Gal(Ω/K) →* E)
    (W : Trunc.Base M.sites (quotient ρ p r) ρ χ p r h),
    W.init.Nonempty → Nonempty (Trunc.Sources W)


theorem sourceLaw (c : Cross K p) {tr : Transitive K}
    (cheb : Chebotarev M.sites) (d : DualityInput M tr p) :
    SourceLaw M p := by
  intro I k _ _ _ _ _ A r h hr E _ _ ε W req
  obtain ⟨inv,ld⟩ := d.low c req
  obtain ⟨inv',hd⟩ := d.high c req hr
  have h4 : p = 2 → 2 ≤ r := fun _ => by omega
  refine sources (inv := inv) W c W.pos h4
    (arithmetic_low c tr cheb ld (Finset.Subset.refl _) A W.residual W.ram W.pos h4)
    (arithmetic_high c tr cheb hd (Finset.Subset.refl _) A W.residual W.ram h4) ?_ ?_
  · rw [low_comp_eq]
    exact ld.scalar
  · rw [low_comp_eq]
    exact ld.compact


theorem mixed_inputs (c : Cross K p) {tr : Transitive K}
    (cheb : Chebotarev M.sites) (d : DualityInput M tr p)
    {S : Finset (FinPrime K)} (req : S.Nonempty) :
    (∃ inv, Literature M.sites S (cycloDigits K Ω p 2) (nu p) inv) ∧
      Mixed.AtQuotients M.sites S (cycloDigits K Ω p 2) p := by
  obtain ⟨inv,ld⟩ := d.low c req
  refine ⟨⟨inv,?_⟩,at_quotients c tr cheb ld⟩
  constructor <;> rw [← low_eq]
  · exact ld.scalar
  · exact ld.compact

#print axioms sourceLaw
#print axioms mixed_inputs
end GlobalProof.FF
end
