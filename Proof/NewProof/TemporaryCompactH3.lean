module

public import NewProof.TemporaryCochains

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The scalar compact degree-three quotient

We use the ordinary inhomogeneous complex in degrees two and higher.
Degree-three boundaries are given by global two-cochains and local
one-cochains, with the negative restriction in the second component.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B L : Type} [Group G] [TopologicalSpace G]
  {X : Sites G P B} {m : ℕ} {ε : G →* (ZMod m)ˣ} {S : Finset P}
  {c d : Scalar₃ G m} {a b : G → G → ZMod m}
local notation "A" => ZMod m

theorem Fills.add (ha : Fills X S ε c a) (hb : Fills X S ε d b) :
    Fills X S ε (c+d) (a+b) where
  lc := lc_pair ha.lc hb.lc (· + ·)
  support := by
    intro r hr g hg x y
    simp only [Pi.add_apply,(ha.support r hr g hg x y).1,(ha.support r hr g hg x y).2,
      (hb.support r hr g hg x y).1,(hb.support r hr g hg x y).2,and_self]
  eq := by
    intro x y z
    simp only [Pi.add_apply,mul_add,← ha.eq x y z,← hb.eq x y z]
    abel

theorem Fills.smul (ha : Fills X S ε c a) (u : A) :
    Fills X S ε (u • c) (u • a) where
  lc := ha.lc.comp (u • ·)
  support := by
    intro r hr g hg x y
    simp only [Pi.smul_apply,(ha.support r hr g hg x y).1,(ha.support r hr g hg x y).2,and_self]
  eq := by
    intro x y z
    simp only [Pi.smul_apply,smul_eq_mul,← ha.eq x y z]
    rw [mul_left_comm]
    simp only [mul_sub,mul_add]

variable [Fintype L] [DecidableEq P] {t : L → B}

def cycles₃ (X : Sites G P B) (ε : G →* Aˣ) (t : L → B) :
    Submodule A (Scalar₃ G m × Local₂ X t m) where
  carrier := {w | Cone₃ X ε t w.1 w.2}
  zero_mem' := by
    change Cone₃ X ε t 0 0
    exact ⟨IsLocallyConstant.const _,fun _ _ _ _ _ _ _ => ⟨rfl,rfl,rfl⟩,
      by intro w x y z; simp,fun _ => IsLocallyConstant.const _,by intro i x y z; simp⟩
  add_mem' := by
    rintro ⟨c,b⟩ ⟨d,a⟩ (z : Cone₃ _ _ _ c b) (u : Cone₃ _ _ _ d a)
    change Cone₃ X ε t (c+d) (b+a)
    refine ⟨lc_pair z.lc u.lc (· + ·),?_,?_,fun i => lc_pair (z.local_lc i)
      (u.local_lc i) (· + ·),?_⟩
    · intro r hr g hg x y v
      obtain ⟨e,f,h⟩ := z.support r hr g hg x y v
      obtain ⟨e',f',h'⟩ := u.support r hr g hg x y v
      simp only [Pi.add_apply,e,f,h,e',f',h',and_self]
    · intro w x y v
      simp only [Pi.add_apply,mul_add]
      calc
        _ = ((ε w).val * c x y v - c (w*x) y v + c w (x*y) v - c w x (y*v) + c w x y) +
            ((ε w).val * d x y v - d (w*x) y v + d w (x*y) v - d w x (y*v) + d w x y) := by abel
        _ = 0 := by rw [z.dc w x y v,u.dc w x y v,add_zero]
    · intro i x y v
      simp only [Pi.add_apply,mul_add,neg_add]
      rw [← z.db i x y v,← u.db i x y v]
      abel
  smul_mem' := by
    rintro a ⟨c,b⟩ (z : Cone₃ _ _ _ c b)
    change Cone₃ X ε t (a • c) (a • b)
    refine ⟨z.lc.comp (a • ·),?_,?_,fun i => (z.local_lc i).comp (a • ·),?_⟩
    · intro r hr g hg x y v
      obtain ⟨e,f,h⟩ := z.support r hr g hg x y v
      simp only [Pi.smul_apply,e,f,h,and_self]
    · intro w x y v
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [mul_left_comm,← mul_sub,← mul_add,← mul_sub,← mul_add,z.dc,mul_zero]
    · intro i x y v
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [mul_left_comm,← mul_sub,← mul_add,← mul_sub,z.db,mul_neg]

def boundaries₃ (X : Sites G P B) (ε : G →* Aˣ) (t : L → B) :
    Submodule A (cycles₃ X ε t) where
  carrier := {w | Exact₃ X ε t w.val.1 w.val.2}
  zero_mem' := by
    change Exact₃ X ε t 0 0
    exact ⟨0,0,⟨IsLocallyConstant.const _,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩,
      by intro x y z; simp⟩,fun _ => IsLocallyConstant.const _,by intro i x y; simp⟩
  add_mem' := by
    rintro z w ⟨f,a,hf,cf,ef⟩ ⟨g,b,hg,cg,eg⟩
    refine ⟨f+g,a+b,hf.add hg,fun i => lc_pair (cf i) (cg i) (· + ·),?_⟩
    intro i x y
    change z.val.2 i x y + w.val.2 i x y = _
    simp only [ef,eg,Pi.add_apply,mul_add]
    abel
  smul_mem' := by
    rintro a z ⟨f,b,hf,cf,ef⟩
    refine ⟨a • f,a • b,hf.smul a,fun i => (cf i).comp (a • ·),?_⟩
    intro i x y
    change a * z.val.2 i x y = _
    simp only [ef,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add,mul_neg]
    rw [mul_left_comm a (ε x).val]

abbrev compactH3 (X : Sites G P B) (ε : G →* Aˣ) (t : L → B) :=
  cycles₃ X ε t ⧸ boundaries₃ X ε t

theorem zero_iff₃ (z : cycles₃ X ε t) :
    (boundaries₃ X ε t).mkQ z = 0 ↔ Exact₃ X ε t z.val.1 z.val.2 :=
  Submodule.Quotient.mk_eq_zero _

#print axioms zero_iff₃
end NewProof.Temporary.PT
end
