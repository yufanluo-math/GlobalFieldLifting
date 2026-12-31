module

public import NewProof.BlocksCharacter
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A fixed finite alphabet costs a bounded number of degrees. All
functions on the alphabet are allowed, including arbitrary lifts and
determinant corrections chosen once and for all. -/
noncomputable section
namespace NewProof.Blocks
open Finset
variable {I J V W Z : Type*} {a b d : ℕ}

variable {p : ℕ}
local notation "A" => ZMod p

def Read (p d : ℕ) (f : Finset I → V) : Prop :=
  ∀ k : V → ZMod p, Low d (fun x => k (f x))

theorem low_of_indicators [Finite V] [DecidableEq V] [AddCommMonoid W] [Module A W]
    (f : Finset I → V) (h : ∀ v, Low d (fun x => if f x = v then (1 : A) else 0))
    (k : V → W) : Low d (fun x => k (f x)) := by
  let := Fintype.ofFinite V
  let F (v : V) (x : Finset I) := (if f x = v then (1 : A) else 0) • k v
  have e : (fun x => k (f x)) = fun x => ∑ v : V, F v x := by
    funext x
    simp [F,ite_smul]
  rw [e]
  exact Low.sum univ F (fun v _ => (h v).map (fun a => a • k v) (fun _ _ => add_smul _ _ _))

namespace Read
variable {f : Finset I → V} {g : Finset I → W}

theorem const (v : V) : Read p d (fun _ : Finset I => v) := fun _ => Low.const _
theorem mono (h : Read p a f) (hab : a ≤ b) : Read p b f := fun k => (h k).mono hab
theorem comp (h : Read p d f) (k : V → W) : Read p d (fun x => k (f x)) :=
  fun u => h (u ∘ k)
theorem pull (k : V → W) (inj : Function.Injective k) (h : Read p d (fun x => k (f x))) :
    Read p d f := by
  intro u
  simpa only [Function.Injective.extend_apply inj] using h (Function.extend k u (fun _ => 0))

theorem low [Finite V] [AddCommMonoid W] [Module A W] (h : Read p d f) (k : V → W) :
    Low d (fun x => k (f x)) := by
  classical
  exact low_of_indicators (p := p) f (fun v => h (fun t => if t = v then 1 else 0)) k

theorem pair [Finite V] [Finite W] (h : Read p a f) (j : Read p b g) :
    Read p (a+b) (fun x => (f x,g x)) := by
  classical
  intro k
  apply low_of_indicators (p := p)
  rintro ⟨v,w⟩
  have e := (h (fun t => if t = v then 1 else 0)).mul (j (fun t => if t = w then 1 else 0))
  simpa only [ite_mul,one_mul,zero_mul,Prod.mk.injEq,ite_and] using e

theorem tuple [Finite V] [Fintype J] (f : Finset I → J → V)
    (h : ∀ j, Read p d (fun x => f x j)) :
    Read p (d*Fintype.card J) f := by
  classical
  let := Fintype.ofFinite V
  intro k
  apply low_of_indicators (p := p)
  intro v
  have l := Low.prod univ (fun j x => if f x j = v j then (1 : A) else 0)
    (fun j _ => h j (fun t => if t = v j then 1 else 0))
  simp only [Fintype.prod_boole,card_univ,← funext_iff] at l
  exact l

end Read

theorem Low.scalar [Fact p.Prime] {f : Finset I → A} (h : Low d f) : Read p (d*(p-1)) f := by
  intro k
  apply low_of_indicators (p := p)
  intro w
  have e : (fun x => if f x = w then (1 : A) else 0) =
      fun x => 1 - (f x - w)^(p-1) := by
    funext x
    by_cases hx : f x = w
    · have hp : 1 < p := (Fact.out : p.Prime).one_lt
      simp [hx,zero_pow (show p-1 ≠ 0 by omega)]
    · rw [if_neg hx,ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hx),sub_self]
  rw [e]
  exact (Low.const _).sub ((h.sub (Low.const w)).pow _)

def cost (p d : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :=
  d * (p-1) * Module.finrank (ZMod p) V

theorem Low.read [Fact p.Prime] [AddCommGroup V] [Module A V] [Finite V]
    {f : Finset I → V} (h : Low d f) : Read p (cost p d V) f := by
  let : FiniteDimensional A V := Module.Finite.of_finite
  let β := Module.finBasis A V
  let k : V → Fin (Module.finrank A V) → A := fun v j => β.coord j v
  have inj : Function.Injective k := fun _ _ e => β.ext_elem_iff.mpr (congrFun e)
  apply Read.pull k inj
  unfold cost
  simpa only [Fintype.card_fin] using
    (Read.tuple (p := p) (d := d*(p-1)) (fun x => k (f x))
      (fun j => (h.map (β.coord j) (map_add _)).scalar))

#print axioms Read.low
#print axioms Read.tuple
#print axioms Low.read
end NewProof.Blocks
end
