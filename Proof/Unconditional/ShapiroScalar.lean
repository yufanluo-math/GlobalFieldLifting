module

public import Unconditional.EulerSlow
public import Unconditional.ShapiroOrder

@[expose] public section



noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
set_option Elab.async false
set_option maxRecDepth 15500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 205000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

open NewProof.Selmer.Standard.Compact LiftingAudit.FiniteSelmerExactCount
variable (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) {ζ : K} (hz : IsPrimitiveRoot ζ p)
    (S : Finset (FinPrime K)) (hn : S.Nonempty)
local notation "l" => place (Y) S (fun _ => 1)
local notation "hl" => NewProof.Selmer.Standard.continuous (Y) S (fun _ => 1)

include F c hz hn in
theorem scalar_upper (s : SlowTower K p) : Upper (trivial ((Y).group S) p) := by
  let A := trivial ((Y).group S) p
  have fin : Finite A.M := inferInstanceAs (Finite (ZMod p))
  have kill : ∀ x : A.M, p^1 • x = 0 := by rw [pow_one]; exact trivial_kill _ p
  haveI : Finite A.H1 := finite_one_of_slow _ p (s S hn A 1 fin kill)
  let L := actualModel (K:=K) F
  let r := Classical.choice (rootSequence c)
  obtain ⟨χ,cχ,eq⟩ := EulerGrowth.cyclo c S
  let B := dual A kill fin cχ
  let e : FiniteDual A B χ 1 := dualPair A kill fin cχ
  have ha : Nat.card A.M = p := trivial_card _ p
  have hb : Nat.card B.M = p := (card_dual e).trans ha
  have ha0 : Nat.card A.H0 = p := (card_invariants A (fun _ _ => rfl)).trans ha
  have hb0 : Nat.card B.H0 = p :=
    (fixed_dual e (character_one r c eq hz) (fun _ _ => rfl)).trans hb
  have h := ortho L r c cχ eq e (global_reciprocity F c.ne r) hn
  unfold Brauer.imageLimit Brauer.bound at h
  have hr := h.trans (tuple_bound L r c cχ eq e)
  rw [hb0,hb] at hr
  obtain ⟨fk,hk⟩ := Brauer.scalar_bound c hz F (fun _ => 1) A (fun _ _ => rfl)
    (AddEquiv.refl _) hn
  haveI : ∀ v : S, Finite (A.restrict ((l) v) ((hl) v)).H2 := fun v =>
    Nat.finite_of_card_ne_zero (all_local c L v.val 1 _ fin kill).pos2.ne'
  haveI : Finite (Tuple₂ l hl A) :=
    inferInstanceAs (Finite (∀ v : S, (A.restrict ((l) v) ((hl) v)).H2))
  haveI : Finite A.H2 := Nat.finite_of_card_ne_zero (by
    rw [card_map (X:=A.H2) («Y»:=Tuple₂ l hl A) (loc₂ l hl A)]
    exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne')
  apply Upper.of_card (A:=A)
  rw [card_map (X:=A.H2) («Y»:=Tuple₂ l hl A) (loc₂ l hl A),ha0,mul_assoc]
  exact (Nat.mul_le_mul_left _ hr).trans hk

def AllSlow (F : Type) [Field F] (p : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc F) E] [FunctionField F E], Cross E p → SlowTower E p

include c F in
theorem euler_from_slow (s : AllSlow F p) : EulerIdentity K p := by
  refine all_euler F c (fun _ hn J op mu => Extension.exists_model F c hn J op mu)
    ?_ (s K c)
  intro E _ _ _ c' hr S' hn'
  obtain ⟨z,hz'⟩ := hr
  exact scalar_upper F c' hz' S' hn' (s E c')

#print axioms scalar_upper
#print axioms euler_from_slow
end GlobalProof.FF.Shapiro
end
