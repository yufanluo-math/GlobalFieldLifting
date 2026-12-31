module

public import NewProof.DiagonalKummer
public import NewProof.MovingLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The scalar calculation for the split-prime pairing. The unramified
row comes from the cyclic algebra, interchange of the factors from
an explicit coboundary, and the dyadic square from the carry in ℤ/4. -/
noncomputable section
namespace NewProof.SplitCup
open NewProof.Moving

variable {G P B H M : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {p m : ℕ} {inv : (X.decomp r → X.decomp r → ZMod m) →ₗ[ZMod m] ZMod m}
  {c : Coordinates X r m} [AddCommGroup M] [Module (ZMod m) M]
local notation "A" => ZMod m
local notation "D" => X.decomp r


def Boundaries (X : Sites G P B) (r : B) (m : ℕ)
    (inv : (X.decomp r → X.decomp r → ZMod m) →ₗ[ZMod m] ZMod m) : Prop :=
  ∀ f : X.decomp r → ZMod m, IsLocallyConstant f →
    inv (fun x y => f y - f (x*y) + f x) = 0

theorem flip (bd : Boundaries X r m inv) (u v : LocalHom X r A) :
    inv (fun x y => u.val x * v.val y) = -inv (fun x y => v.val x * u.val y) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  have e : (fun x y => u.val x * v.val y) + (fun x y => v.val x * u.val y) =
      fun x y => -(u.val y * v.val y) - -(u.val (x*y) * v.val (x*y)) + -(u.val x * v.val x) := by
    funext x y
    simp only [Pi.add_apply,u.add,v.add]
    ring
  rw [e]
  exact bd _ (lc_pair u.lc v.lc (fun a b => -(a*b)))

theorem unram_row [CommGroup H] [NeZero m]
    (h : Diagonal.Kummer H (atInertia X r) (1 : D →* Aˣ) c.un.val inv)
    (f : LocalHom X r A) :
    inv (fun x y => c.un.val x * f.val y) = f.val (atInertia X r) := by
  simpa using h.fixed f.lc (fun x y => by simp [f.add])

def carry (a : ZMod 4) : ZMod 2 := ((a.val / 2 : ℕ) : ZMod 2)
def modTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _

theorem carry_identity : ∀ a b : ZMod 4,
    carry b - carry (a+b) + carry a = modTwo a * modTwo b := by decide

theorem dyadic_square {inv : (X.decomp r → X.decomp r → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (bd : Boundaries X r 2 inv) (f : LocalHom X r (ZMod 2))
    (d : LocalHom X r (ZMod 4)) (hd : ∀ x, modTwo (d.val x) = f.val x) :
    inv (fun x y => f.val x * f.val y) = 0 := by
  have eq : (fun x y => f.val x * f.val y) =
      fun x y => carry (d.val y) - carry (d.val (x*y)) + carry (d.val x) := by
    funext x y
    rw [d.add,carry_identity,hd,hd]
  rw [eq]
  exact bd _ (d.lc.comp carry)

#print axioms flip
#print axioms unram_row
#print axioms dyadic_square
end NewProof.SplitCup
end
