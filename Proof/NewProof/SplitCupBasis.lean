module

public import NewProof.SplitCupScalar
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The two tame generators determine every additive character to a
finite ℤ/m-module. These are the only generators used in the calculation. -/
noncomputable section
namespace NewProof.SplitCup
open NewProof.Moving

variable {G P B H M : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {p m : ℕ} {inv : (X.decomp r → X.decomp r → ZMod m) →ₗ[ZMod m] ZMod m}
  {c : Coordinates X r m} [AddCommGroup M] [Module (ZMod m) M]
local notation "A" => ZMod m
local notation "D" => X.decomp r


def Generated (X : Sites G P B) (r : B) (m : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module (ZMod m) W] [Finite W]
    (f g : LocalHom X r W), f.val (atFrob X r) = g.val (atFrob X r) →
    f.val (atInertia X r) = g.val (atInertia X r) → f.val = g.val

def make (c : Coordinates X r m) (u v : M) : LocalHom X r M where
  val x := c.un.val x • u + c.ra.val x • v
  lc := lc_pair c.un.lc c.ra.lc (fun a b => a • u + b • v)
  add x y := by rw [c.un.add,c.ra.add,add_smul,add_smul]; abel

@[simp] theorem at_frob (u v : M) :
    (make c u v).val (atFrob X r) = u := by simp [make,c.un_φ,c.ra_φ]
@[simp] theorem at_inertia (u v : M) :
    (make c u v).val (atInertia X r) = v := by simp [make,c.un_τ,c.ra_τ]

theorem expand [Finite M] (gen : Generated X r m) (c : Coordinates X r m)
    (f : LocalHom X r M) (x : D) :
    f.val x = c.un.val x • f.val (atFrob X r) + c.ra.val x • f.val (atInertia X r) :=
  congrFun (gen M f (make c (f.val (atFrob X r)) (f.val (atInertia X r)))
    (at_frob _ _).symm (at_inertia _ _).symm) x

theorem higher_square (gen : Generated X r 2) (c : Coordinates X r 2)
    (d : Coordinates X r 4) {inv : (D → D → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (bd : Boundaries X r 2 inv) :
    inv (fun x y => c.ra.val x * c.ra.val y) = 0 := by
  let f : LocalHom X r (ZMod 2) :=
    { val := fun x => modTwo (d.ra.val x)
      lc := d.ra.lc.comp modTwo
      add := fun x y => by rw [d.ra.add,map_add] }
  have eq : f.val = c.ra.val := gen _ _ _ (by simp [f,d.ra_φ,c.ra_φ]) (by simp [f,d.ra_τ,c.ra_τ])
  exact dyadic_square bd c.ra d.ra (congrFun eq)

theorem prime_square [Fact p.Prime] (gen : Generated X r p) (c : Coordinates X r p)
    (dyadic : p = 2 → Nonempty (Coordinates X r 4))
    {inv : (D → D → ZMod p) →ₗ[ZMod p] ZMod p} (bd : Boundaries X r p inv) :
    inv (fun x y => c.ra.val x * c.ra.val y) = 0 := by
  by_cases e : p = 2
  · subst p
    obtain ⟨d⟩ := dyadic rfl
    exact higher_square gen c d bd
  · have h := flip bd c.ra c.ra
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hp : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm e)
      have hr := ZMod.val_natCast_of_lt hp
      intro he
      rw [Nat.cast_ofNat,he,ZMod.val_zero] at hr
      contradiction
    apply (mul_eq_zero.mp _).resolve_left h2
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h

#print axioms expand
#print axioms prime_square
end NewProof.SplitCup
end
