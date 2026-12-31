module

public import Unconditional.EulerQuiet
public import Unconditional.EulerKummerValuation
public import Unconditional.GlobalKummer

@[expose] public section


/-!
# Uniform character bound over a function field

Only the degrees of the exceptional primes in the original field and
an upper bound for the genus will enter the constant-tower estimate.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [IsFunctionField k K] {p : ℕ} [Fact p.Prime]
  (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

def outsideSet (S : Finset (Place k K)) (σ : Γ) :=
  ∃ (a : Point K) (g : D a), intrinsicPrime k a.v ∉ S ∧ g ∈ I a ∧ g.val = σ

include F₀ in
theorem scalar_characters {P : Place k K} {g : ℕ} (c : Cross K p)
    {ζ : K} (hz : IsPrimitiveRoot ζ p) (hP : P.deg = 1) (hg : genusInt k K ≤ g)
    (S : Finset (Place k K)) :
    Finite (Quiet (outsideSet S) (ZMod p)) ∧
      Nat.card (Quiet (outsideSet S) (ZMod p)) ≤ classBound p g S.card := by
  let J := Quiet (outsideSet S) (ZMod p)
  choose x hx using fun i : J =>
    Kummer.character_surj hz i.val i.property.1 i.property.2.1
  have hs : separated p x := by
    intro i j u h
    apply Subtype.ext
    funext σ
    have he := (Kummer.character_zero (E:=Ω) hz (x i / x j)).mpr ⟨u,h⟩ σ
    rw [Kummer.character_div,hx,hx] at he
    exact sub_eq_zero.mp he
  have hp : (p : K) ≠ 0 := fun h =>
    c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)
  apply kummer_classes P hP hg hp S x hs
  intro i v hv
  obtain ⟨w,rfl⟩ := (Brauer.placesEquiv k K).surjective v
  obtain ⟨y,hy⟩ := Kummer.root_exists (p:=p) (E:=Ω) (x i)
  apply order_dvd F₀ (base w) k c (x i) hy
  intro σ hσ
  apply (Kummer.character_eq_zero_iff hz _ _ hy).mp
  rw [hx]
  exact i.property.2.2 _ ⟨base w,σ,hv,hσ,rfl⟩

include F₀ in
theorem characters {P : Place k K} {g s j : ℕ} (c : Cross K p)
    {ζ : K} (hz : IsPrimitiveRoot ζ p) (hP : P.deg = 1) (hg : genusInt k K ≤ g)
    (S : Finset (Place k K)) (hs : S.card ≤ s)
    {M : Type} [AddCommGroup M] [Finite M] (hk : ∀ x : M, p^j • x = 0) :
    Finite (Quiet (outsideSet S) M) ∧
      Nat.card (Quiet (outsideSet S) M) ≤ (classBound p g s + 1) ^ Nat.card M := by
  apply quiet_count _ (Nat.succ_pos _) hk
  apply bounded_mono (scalar_characters F₀ c hz hP hg S)
  exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (Fact.out : p.Prime).pos hs))

#print axioms characters
end GlobalProof.FF.EulerGrowth
end
