module

public import NewProof.MovingNumberUnramified

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Continuous scalar cohomology and its unramified vanishing. -/
noncomputable section
namespace NewProof.Moving.Number
open Inertia
set_option maxRecDepth 6000
set_option maxHeartbeats 280000
variable {G P B : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m} {Sa : Finset P}


def Closed (ε : G →* (ZMod m)ˣ) (c : G → G → ZMod m) : Prop :=
  ∀ x y z, (ε x).val * c y z - c (x*y) z + c x (y*z) - c x y = 0

def Coboundary (ε : G →* (ZMod m)ˣ) (c : G → G → ZMod m) : Prop :=
  ∃ f : G → ZMod m, IsLocallyConstant f ∧
    ∀ x y, c x y = (ε x).val * f y - f (x*y) + f x

omit [TopologicalSpace G] in
theorem assoc_of_closed {c : G → G → ZMod m} (h : Closed ε c) (x y z : G) :
    c x y + c (x*y) z = (ε x).val * c y z + c x (y*z) := by
  rw [show c x y = (ε x).val * c y z - c (x*y) z + c x (y*z) from
    (sub_eq_zero.mp (h x y z)).symm]
  abel

omit [TopologicalSpace G] in
theorem closed_delta (f : G → ZMod m) :
    Closed ε (fun x y => (ε x).val * f y - f (x*y) + f x) := by
  intro x y z
  dsimp only
  rw [map_mul,Units.val_mul,mul_add,mul_sub,← mul_assoc,mul_assoc x]
  abel

variable [IsTopologicalGroup G]

theorem continuous_delta (he : IsLocallyConstant ε) (f : G → ZMod m) (hf : IsLocallyConstant f) :
    IsLocallyConstant (Function.uncurry (fun x y => (ε x).val * f y - f (x*y) + f x)) :=
  ((((he.comp_continuous continuous_fst).prodMk (hf.comp_continuous continuous_snd)).prodMk
    (hf.comp_continuous continuous_mul)).prodMk (hf.comp_continuous continuous_fst)).comp
      (fun a => a.1.1.1.val * a.1.1.2 - a.1.2 + a.2)

variable [CompactSpace (X.decomp r)] [NeZero m]

theorem unram_boundary (fr : UnramifiedFree X r) (n : InertialNormal X r)
    (ψ : X.decomp r →* (ZMod m)ˣ) (he : IsLocallyConstant ψ)
    (eu : ∀ a : X.decomp r, (a:G) ∈ X.inertia r → ψ a = 1)
    (w : X.decomp r → X.decomp r → ZMod m) (lc : IsLocallyConstant (Function.uncurry w))
    (hu : UnramLocal₂ X r w) (closed : Closed ψ w) :
    Coboundary ψ w := by
  let c := fun x y => w x y - (ψ x).val * w 1 1
  have h : Normalized ψ c := by
    constructor
    · intro y
      simpa only [c,map_one,Units.val_one,one_mul,sub_self,zero_add] using closed 1 1 y
    · intro x
      simpa only [c,one_mul,mul_one,sub_add_cancel,neg_sub,neg_zero]
        using congrArg Neg.neg (closed x 1 1)
    · intro x y z
      change w x y - (ψ x).val * w 1 1 + (w (x*y) z - (ψ (x*y)).val * w 1 1) =
        (ψ x).val * (w y z - (ψ y).val * w 1 1) + (w x (y*z) - (ψ x).val * w 1 1)
      rw [map_mul,Units.val_mul,mul_sub,← mul_assoc,show w x y =
        (ψ x).val * w y z - w (x*y) z + w x (y*z) from (sub_eq_zero.mp (closed x y z)).symm]
      abel
  have hc : IsLocallyConstant (Function.uncurry c) :=
    (lc.prodMk (he.comp_continuous continuous_fst)).comp (fun a => a.1 - a.2.val * w 1 1)
  have uc : UnramLocal₂ X r c := by
    intro a ha x y
    simp only [c,(hu a ha x y).1,(hu a ha x y).2,map_mul,eu a ha,mul_one,and_self]
  obtain ⟨z,hz,e⟩ := unram_normalized fr n ψ he eu c hc uc h
  refine ⟨fun x => w 1 1 - z x,hz.comp (fun a => w 1 1 - a),?_⟩
  intro x y
  dsimp only
  rw [mul_sub,e]
  unfold c
  abel

#print axioms unram_boundary
end NewProof.Moving.Number
