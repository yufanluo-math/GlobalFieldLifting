module

public import NewProof.TemporaryScalarExtension
public import NewProof.MovingNumberBrauerLaw

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local and absolute scalar H²

A scalar invariant is originally defined on cohomology. Pulling it
back to the cocycles, and then extending along the inclusion of this
submodule, is valid even if m is a nonprime prime power.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving Moving.Number
variable {G H P B : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {X : Sites G P B} {m : ℕ} {ε : G →* (ZMod m)ˣ}
local notation "A" => ZMod m

def scalarCycles (ε : G →* Aˣ) : Submodule A (G → G → A) where
  carrier := {a | IsLocallyConstant (Function.uncurry a) ∧ Closed ε a}
  zero_mem' := ⟨IsLocallyConstant.const _,by intro x y z; simp⟩
  add_mem' := by
    rintro a b ⟨ha,ca⟩ ⟨hb,cb⟩
    refine ⟨lc_pair ha hb (· + ·),?_⟩
    intro x y z
    simp only [Pi.add_apply,mul_add]
    rw [← sub_eq_zero.mp (ca x y z),← sub_eq_zero.mp (cb x y z)]
    abel
  smul_mem' := by
    rintro u a ⟨ha,ca⟩
    refine ⟨ha.comp (u • ·),?_⟩
    intro x y z
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm,← mul_sub,← mul_add,← mul_sub,ca,mul_zero]

def scalarBoundaries (ε : G →* Aˣ) : Submodule A (scalarCycles ε) where
  carrier := {a | Coboundary ε a.val}
  zero_mem' := ⟨0,IsLocallyConstant.const _,by intro x y; simp⟩
  add_mem' := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g,lc_pair hf hg (· + ·),?_⟩
    intro x y
    change u.val x y + v.val x y = _
    simp only [ef,eg,Pi.add_apply,mul_add]
    abel
  smul_mem' := by
    rintro a u ⟨f,hf,ef⟩
    refine ⟨a • f,hf.comp (a • ·),?_⟩
    intro x y
    change a * u.val x y = _
    simp only [ef,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add]
    rw [mul_left_comm a (ε x).val]

abbrev scalarH2 (ε : G →* Aˣ) := scalarCycles ε ⧸ scalarBoundaries ε

def restrictCycles (ε : G →* Aˣ) (i : H →* G) (hi : Continuous i) :
    scalarCycles ε →ₗ[A] scalarCycles (ε.comp i) where
  toFun a := ⟨fun x y => a.val (i x) (i y),
    a.property.1.comp_continuous (hi.prodMap hi),by
      intro x y z
      simp only [MonoidHom.comp_apply,map_mul]
      exact a.property.2 (i x) (i y) (i z)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def restrictH2 (ε : G →* Aˣ) (i : H →* G) (hi : Continuous i) :
    scalarH2 ε →ₗ[A] scalarH2 (ε.comp i) :=
  (scalarBoundaries ε).liftQ
    ((scalarBoundaries (ε.comp i)).mkQ.comp (restrictCycles ε i hi)) (by
      rintro a ⟨f,hf,ef⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨f ∘ i,hf.comp_continuous hi,?_⟩
      intro x y
      change a.val (i x) (i y) = _
      rw [ef]
      simp only [Function.comp_apply,MonoidHom.comp_apply,map_mul])

abbrev ScalarInvariants (X : Sites G P B) (ε : G →* Aˣ) :=
  ∀ r, scalarH2 (ε.comp (X.decomp r).subtype) →ₗ[A] A

variable [NeZero m]

def extended (I : ScalarInvariants X ε) : Invariants X m :=
  fun r => (extend_scalar _ ((I r).comp (scalarBoundaries (ε.comp (X.decomp r).subtype)).mkQ)).choose

theorem extended_eq (I : ScalarInvariants X ε) (r : B)
    (a : X.decomp r → X.decomp r → A) (ha : IsLocallyConstant (Function.uncurry a))
    (ca : Closed (ε.comp (X.decomp r).subtype) a) :
    extended I r a = I r ((scalarBoundaries _).mkQ ⟨a,ha,ca⟩) :=
  (extend_scalar _ ((I r).comp (scalarBoundaries (ε.comp (X.decomp r).subtype)).mkQ)).choose_spec
    ⟨a,ha,ca⟩

/-- Injectivity of the local invariant and global reciprocity on H². -/
structure Brauer (X : Sites G P B) (ε : G →* Aˣ) (I : ScalarInvariants X ε) : Prop where
  local_injective : ∀ r, Function.Injective (I r)
  sum : ∀ z : scalarH2 ε, ∃ u : P → A,
    (∀ r, I r (restrictH2 ε (X.decomp r).subtype continuous_subtype_val z) = u (X.prime r)) ∧
      ∃ S : Finset P, (∀ v ∉ S, u v = 0) ∧ ∑ v ∈ S, u v = 0

theorem Brauer.law {I : ScalarInvariants X ε} (h : Brauer X ε I) :
    BrauerLaw X ε (extended I) where
  localInvariant := by
    intro r c lc hc
    rw [extended_eq I r c lc hc,← map_zero (I r),(h.local_injective r).eq_iff]
    exact Submodule.Quotient.mk_eq_zero _
  sum := by
    intro c lc hc
    obtain ⟨u,hu,hs⟩ := h.sum ((scalarBoundaries ε).mkQ ⟨c,lc,hc⟩)
    refine ⟨u,?_,hs⟩
    intro r
    rw [extended_eq I r _ (restrict_lc lc) (restrict_closed hc)]
    exact hu r

#print axioms extended_eq
#print axioms Brauer.law
end NewProof.Temporary.PT
end
