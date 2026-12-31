module

public import NewProof.TemporaryCompactH3

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The compact degree-three trace from scalar invariants

For a compact three-cocycle (c,b), local triviality gives a global
two-cochain a with da=c. Removing its differential leaves the local
two-cocycles res a + b. Reciprocity makes their sum independent of a.
Local invariants vanish on the remaining local boundaries.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B L : Type} [Group G] [TopologicalSpace G]
  {X : Sites G P B} {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m}
  [Fintype L] [DecidableEq P] {t : L → B}
local notation "A" => ZMod m
local notation "Z" => cycles₃ X ε t

structure TraceInputs (X : Sites G P B) (ε : G →* Aˣ) (inv : Invariants X m) (t : L → B) : Prop where
  injection : ThirdInjection X ε t
  reciprocity : ∀ c : G → G → A, IsLocallyConstant (Function.uncurry c) →
    Supported₂ X (places X t) c →
    (∀ x y z, (ε x).val * c y z - c (x*y) z + c x (y*z) - c x y = 0) →
      ∑ i, inv (t i) (restrict₂ X (t i) c) = 0
  boundary : ∀ i, ∀ f : X.decomp (t i) → A, IsLocallyConstant f →
    inv (t i) (fun x y => (ε x).val * f y - f (x*y) + f x) = 0

def scalarSum (inv : Invariants X m) (t : L → B) (a : G → G → A) (b : Local₂ X t m) : A :=
  ∑ i, inv (t i) (restrict₂ X (t i) a + b i)

variable {a d : G → G → ZMod m} {b : Local₂ X t m} {c : Scalar₃ G m}

theorem local_closed (z : Cone₃ X ε t c b) (ha : Fills X (places X t) ε c a) (i : L) :
    let f := restrict₂ X (t i) a + b i
    IsLocallyConstant (Function.uncurry f) ∧
      ∀ x y w : X.decomp (t i), (ε x).val * f y w - f (x*y) w + f x (y*w) - f x y = 0 := by
  refine ⟨lc_pair (ha.lc.comp_continuous (show Continuous
    (fun s : X.decomp (t i) × X.decomp (t i) => ((s.1:G),(s.2:G))) from
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) (z.local_lc i) (· + ·),?_⟩
  intro x y w
  simp only [Pi.add_apply,restrict₂,Subgroup.coe_mul,mul_add]
  calc
    _ = ((ε x).val * a y w - a (x*y:G) w + a x (y*w:G) - a x y) +
        ((ε x).val * b i y w - b i (x*y) w + b i x (y*w) - b i x y) := by abel
    _ = 0 := by rw [ha.eq,z.db,add_neg_cancel]

namespace TraceInputs
variable (H : TraceInputs X ε inv t)

include H in
theorem sum_eq (ha : Fills X (places X t) ε c a) (hd : Fills X (places X t) ε c d) :
    scalarSum inv t a b = scalarSum inv t d b := by
  have e : scalarSum inv t a b - scalarSum inv t d b =
      ∑ i, inv (t i) (restrict₂ X (t i) (a-d)) := by
    unfold scalarSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_sub,add_sub_add_right_eq_sub]
    rfl
  refine sub_eq_zero.mp (e.trans (H.reciprocity _ (lc_pair ha.lc hd.lc (· - ·)) ?_ ?_))
  · intro r hr g hg x y
    simp only [Pi.sub_apply,(ha.support r hr g hg x y).1,(ha.support r hr g hg x y).2,
      (hd.support r hr g hg x y).1,(hd.support r hr g hg x y).2,and_self]
  · intro x y z
    simp only [Pi.sub_apply,mul_sub]
    calc
      _ = ((ε x).val * a y z - a (x*y) z + a x (y*z) - a x y) -
          ((ε x).val * d y z - d (x*y) z + d x (y*z) - d x y) := by abel
      _ = 0 := by rw [ha.eq,hd.eq,sub_self]

def value (H : TraceInputs X ε inv t) (z : Z) :=
  scalarSum inv t ((show Cone₃ X ε t z.val.1 z.val.2 from z.property).fills H.injection).choose z.val.2

theorem value_eq (z : Z) (ha : Fills X (places X t) ε z.val.1 a) :
    H.value z = scalarSum inv t a z.val.2 :=
  H.sum_eq ((show Cone₃ X ε t z.val.1 z.val.2 from z.property).fills H.injection).choose_spec ha

def linear : Z →ₗ[A] A where
  toFun := H.value
  map_add' := by
    intro z w
    obtain ⟨a,ha⟩ := (show Cone₃ X ε t z.val.1 z.val.2 from z.property).fills H.injection
    obtain ⟨b,hb⟩ := (show Cone₃ X ε t w.val.1 w.val.2 from w.property).fills H.injection
    rw [H.value_eq (z+w) (ha.add hb),H.value_eq _ ha,H.value_eq _ hb]
    unfold scalarSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_add]
    congr 1
    change (restrict₂ X _ a + restrict₂ X _ b) + (z.val.2 i + w.val.2 i) = _
    abel
  map_smul' := by
    intro x z
    obtain ⟨a,ha⟩ := (show Cone₃ X ε t z.val.1 z.val.2 from z.property).fills H.injection
    rw [H.value_eq (x • z) (ha.smul x),H.value_eq _ ha]
    change scalarSum inv t _ _ = x • scalarSum inv t _ _
    unfold scalarSum
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul,smul_add]
    rfl

theorem boundaries : boundaries₃ X ε t ≤ H.linear.ker := by
  rintro z ⟨a,f,ha,hf,ef⟩
  change H.value z = 0
  rw [H.value_eq _ ha]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have eq : restrict₂ X (t i) a + z.val.2 i =
      -(fun x y : X.decomp (t i) => (ε x).val * f i y - f i (x*y) + f i x) := by
    funext x y
    simp only [Pi.add_apply,Pi.neg_apply,restrict₂,ef]
    abel
  rw [eq,map_neg,H.boundary i _ (hf i),neg_zero]

def trace : compactH3 X ε t →ₗ[A] A := (boundaries₃ X ε t).liftQ H.linear H.boundaries

theorem trace_mk (z : Z) (ha : Fills X (places X t) ε z.val.1 a) :
    H.trace ((boundaries₃ X ε t).mkQ z) = scalarSum inv t a z.val.2 := H.value_eq z ha

#print axioms trace
#print axioms trace_mk
end TraceInputs
end NewProof.Temporary.PT
end
