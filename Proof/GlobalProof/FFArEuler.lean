module

public import GlobalProof.FFArInputs

@[expose] public section


/-!
# Selmer orders over a global function field

We deduce the exact sequence from compact duality and ordinary H³ = 0,
and cancel the local and global Euler factors. The support has to be
nonempty at all stages. Every prime has residue characteristic away
from p, so no local degree correction occurs.
-/
noncomputable section
namespace GlobalProof.FFTheorems
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 68000
variable {Γ P R : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {L : P → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] {p : ℕ} [Fact p.Prime] [CommRing R]
  {Y : Places Γ L} {u : Γ →* ℤ_[p]ˣ}
  {inv : ∀ v, Γ → (L v → L v → RationalCircle) → RationalCircle}
  (A : FFTheorems Y u R inv) {S : Finset P} (req : S.Nonempty)
  (f : P → Γ) (χ : Y.group S →* ℤ_[p]ˣ) (hχ : χ.comp (Y.proj S) = u)
  (T D : Action R (Y.group S)) (j : ℕ) (e : FiniteDual T D χ j)
local notation "loc" => place Y S f
local notation "hc" => Standard.continuous Y S f
variable (t : LocalPairings (place Y S f) (Standard.continuous Y S f) T D)
  (form : ∀ v, CupFormula (T := atLocal (place Y S f) (Standard.continuous Y S f) T v)
    (D := atLocal (place Y S f) (Standard.continuous Y S f) D v) (fun x y => e.e.pair x y) (inv v (f v)) (t v))

include A req hχ form in
theorem pt : NineTerm loc hc T D t := by
  let : TopologicalSpace T.M := ⊥
  let : DiscreteTopology T.M := ⟨rfl⟩
  have ht : Continuous (fun x : Y.group S × T.M => T.act x.1 x.2) :=
    (IsLocallyConstant.iff_continuous _).mp (T.lc_action continuous_fst
      ((IsLocallyConstant.of_discrete (id : T.M → T.M)).comp_continuous continuous_snd))
  have := (A.finite S req D j e.finiteD e.torsionD).1
  obtain ⟨q⟩ := A.compact S req f χ hχ T D j e ht
  exact nine_term loc hc T ht D q t form
    (fun z hz _ => A.high S req T j e.finiteT e.torsionT ht z hz)
    (A.compactThree S req f χ hχ T D j e ht)

include A req hχ form in
theorem greenberg_wiles : OrderFormula loc hc T D t := by
  have := e.finiteD
  have := (A.finite S req D j e.finiteD e.torsionD).1
  have := (A.finite S req T j e.finiteT e.torsionT).2
  have fac (v : S) := A.localEuler v (atLocal loc hc T v) j e.finiteT e.torsionT
  have pos : 0 < ∏ v : S, Nat.card (atLocal loc hc T v).H2 := by
    apply Finset.prod_pos
    intro v _
    have := (fac v).1
    exact Nat.card_pos
  have prod : (∏ v : S, Nat.card (atLocal loc hc T v).H1) =
      (∏ v : S, Nat.card (atLocal loc hc T v).H2) *
      (∏ v : S, Nat.card (atLocal loc hc T v).H0) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (fac v).2
  intro Z
  have ord := order_before_euler loc hc T D t (A.pt req f χ hχ T D j e t form) Z
  rw [prod,A.globalEuler S req T j e.finiteT e.torsionT] at ord
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.card_pos (α := T.H2)) pos)
  exact (Eq.trans (Eq.trans (by ac_rfl) ord) (by ac_rfl))

#print axioms pt
#print axioms greenberg_wiles
end GlobalProof.FFTheorems
end
