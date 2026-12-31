module

public import NewProof.TemporaryCochains

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The ordinary continuous third cohomology of the scalar module,
and the actual localization homomorphisms on this quotient. -/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {m : ℕ} {ε : G →* (ZMod m)ˣ}
local notation "A" => ZMod m

def scalarCycles₃ (ε : G →* Aˣ) : Submodule A (Scalar₃ G m) where
  carrier := {w | Continuous₃ w ∧ Closed₃ ε w}
  zero_mem' := ⟨IsLocallyConstant.const _,by intro w x y z; simp⟩
  add_mem' := by
    rintro c d ⟨hc,dc⟩ ⟨hd,dd⟩
    refine ⟨lc_pair hc hd (· + ·),?_⟩
    intro w x y v
    simp only [Pi.add_apply,mul_add]
    calc
      _ = ((ε w).val * c x y v - c (w*x) y v + c w (x*y) v - c w x (y*v) + c w x y) +
          ((ε w).val * d x y v - d (w*x) y v + d w (x*y) v - d w x (y*v) + d w x y) := by abel
      _ = 0 := by rw [dc w x y v,dd w x y v,add_zero]
  smul_mem' := by
    rintro u c ⟨hc,dc⟩
    refine ⟨hc.comp (u • ·),?_⟩
    intro w x y v
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm,← mul_sub,← mul_add,← mul_sub,← mul_add,dc,mul_zero]

def scalarBoundaries₃ (ε : G →* Aˣ) : Submodule A (scalarCycles₃ ε) where
  carrier := {c | ∃ a : G → G → A, IsLocallyConstant (Function.uncurry a) ∧
    ∀ x y z, (ε x).val * a y z - a (x*y) z + a x (y*z) - a x y = c.val x y z}
  zero_mem' := ⟨0,IsLocallyConstant.const _,by intro x y z; simp⟩
  add_mem' := by
    rintro c d ⟨a,ca,ha⟩ ⟨b,cb,hb⟩
    refine ⟨a+b,lc_pair ca cb (· + ·),?_⟩
    intro x y z
    change _ = c.val x y z + d.val x y z
    simp only [Pi.add_apply,mul_add,← ha x y z,← hb x y z]
    abel
  smul_mem' := by
    rintro u c ⟨a,ca,ha⟩
    refine ⟨u • a,ca.comp (u • ·),?_⟩
    intro x y z
    change _ = u * c.val x y z
    simp only [Pi.smul_apply,smul_eq_mul,← ha x y z]
    rw [mul_left_comm]
    simp only [mul_sub,mul_add]

abbrev scalarH3 (ε : G →* Aˣ) := scalarCycles₃ ε ⧸ scalarBoundaries₃ ε

def restrictCycles₃ (ε : G →* Aˣ) (i : H →* G) (hi : Continuous i) :
    scalarCycles₃ ε →ₗ[A] scalarCycles₃ (ε.comp i) where
  toFun a := ⟨fun x y z => a.val (i x) (i y) (i z),
    a.property.1.comp_continuous (hi.prodMap (hi.prodMap hi)),by
      intro x y z w
      simp only [MonoidHom.comp_apply,map_mul]
      exact a.property.2 (i x) (i y) (i z) (i w)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def restrictH3 (ε : G →* Aˣ) (i : H →* G) (hi : Continuous i) :
    scalarH3 ε →ₗ[A] scalarH3 (ε.comp i) :=
  (scalarBoundaries₃ ε).liftQ
    ((scalarBoundaries₃ (ε.comp i)).mkQ.comp (restrictCycles₃ ε i hi)) (by
      rintro a ⟨f,hf,ef⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨fun x y => f (i x) (i y),hf.comp_continuous (hi.prodMap hi),?_⟩
      intro x y z
      change _ = a.val (i x) (i y) (i z)
      simp only [MonoidHom.comp_apply,map_mul]
      exact ef (i x) (i y) (i z))

#print axioms restrictH3
end NewProof.Temporary.PT
end
