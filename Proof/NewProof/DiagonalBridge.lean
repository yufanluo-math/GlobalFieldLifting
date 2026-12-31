module

public import NewProof.DiagonalCoordinates
public import NewProof.DiagonalTests
public import NewProof.DiagonalFixed
public import NewProof.DiagonalRigidity

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar-quotient cocycles in the finite generator complex
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n R S : Type*} [DecidableEq n] [CommRing R] [CommRing S] (e : n)

def col (X : Matrix n n S) : Matrix (Idx e) Unit S := Matrix.replicateCol Unit (project e X)

def rep (V : Matrix (Idx e) Unit S) : Matrix n n S := sectionM e fun i => V i ()

@[simp] theorem col_rep (V : Matrix (Idx e) Unit S) : col e (rep e V) = V := by
  ext i u
  cases u
  simp only [col, rep, project_sectionM, Matrix.replicateCol_apply]

theorem col_congr {X Y : Matrix n n S} : col e X = col e Y ↔ Congr X Y := by
  rw [← project_eq_iff e]
  exact ⟨fun h => funext fun i => congrArg (fun V : Matrix (Idx e) Unit S => V i ()) h,
    fun h => congrArg (Matrix.replicateCol Unit) h⟩

@[simp] theorem col_zero : col e (0 : Matrix n n S) = 0 := by
  ext; simp [col]

theorem col_add (X Y : Matrix n n S) : col e (X+Y) = col e X + col e Y := by
  ext; simp [col]

theorem col_sub (X Y : Matrix n n S) : col e (X-Y) = col e X - col e Y := by
  ext; simp [col]

theorem col_smul (c : S) (X : Matrix n n S) : col e (c • X) = c • col e X := by
  ext; simp [col]

theorem continuous_col [TopologicalSpace S] [IsTopologicalRing S] :
    Continuous (col (S := S) e) :=
  continuous_matrix fun i _ => (continuous_apply i).comp (continuous_project e)

theorem continuous_rep [TopologicalSpace S] :
    Continuous (rep (S := S) e) :=
  (continuous_section e).comp (continuous_pi fun i => continuous_id.matrix_elem i ())

variable [Fintype n] {H : Subgroup (GL n R)} (t : R)

def diagIndex {j : n} (h : j ≠ e) : Idx e :=
  ⟨(j,j), fun he => h (Prod.mk.inj he).1⟩

def rows (H : Subgroup (GL n R)) : Set (H × (Idx e → R)) :=
  {u | ∃ i : n, u.1.val.val = 1 + single i i t ∧
    ∃ (j : n) (hj : j ≠ e), u.2 = Pi.single (diagIndex e hj) 1}

abbrev representation (H : Subgroup (GL n R)) := (action e).comp H.subtype

theorem continuous_representation [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (representation e H) := (continuous_action e).comp continuous_subtype_val

theorem col_ad (A : GL n S) (X : Matrix n n S) :
    col e (ad A X) = (action e A).val * col e X := by
  ext i u
  exact congrFun (action_vec_project e A X).symm i

variable [Algebra R S]

theorem coord_change (a : H) : CoeffRep (representation e H) S a =
    action e (inclusion H (algebraMap R S) a) := action_map e _ _

theorem test_at {j : n} (hj : j ≠ e) (X : Matrix n n S) :
    (∑ b : Idx e, algebraMap R S ((Pi.single (diagIndex e hj) 1 : Idx e → R) b) * col e X b ()) =
      X j j - X e e := by
  simp only [Pi.single_apply, apply_ite (algebraMap R S), map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [col, project_apply, diagIndex]

theorem passes_iff (f : H → Matrix n n S) :
    Passes (rows e t H) (col e ∘ f) ↔ Tests t f := by
  constructor
  · intro h i a ha k l
    have he (j : n) : f a j j = f a e e := by
      by_cases hj : j = e
      · rw [hj]
      have hh := h (a, Pi.single (diagIndex e hj) 1) ⟨i, ha, j, hj, rfl⟩
      exact sub_eq_zero.mp ((test_at (R := R) e hj (f a)).symm.trans hh)
    exact (he k).trans (he l).symm
  · rintro h ⟨a, v⟩ ⟨i, ha, j, hj, he⟩
    change v = _ at he
    subst v
    exact (test_at (R := R) e hj (f a)).trans (sub_eq_zero.mpr (h i a ha j e))

theorem col_crossed {f : H → Matrix n n S} (hf : Crossed (inclusion H (algebraMap R S)) f) (a b : H) :
    col e (f (a*b)) = col e (f a) + (CoeffRep (representation e H) S a).val * col e (f b) := by
  rw [coord_change, ← col_ad, ← col_add]
  exact (col_congr e).mpr (hf a b)

theorem rep_crossed {f : H → Matrix (Idx e) Unit S}
    (hf : ∀ a b, f (a*b) = f a + (CoeffRep (representation e H) S a).val * f b) :
    Crossed (inclusion H (algebraMap R S)) (rep e ∘ f) := by
  intro a b
  apply (col_congr e).mp
  rw [col_add, col_ad, ← coord_change]
  simp only [Function.comp_apply, col_rep, hf]

theorem col_boundary (v : Idx e → S) (a : H) :
    col e (boundary (inclusion H (algebraMap R S)) (sectionM e v) a) =
    (CoeffRep (representation e H) S a).val * Matrix.replicateCol Unit v -
      Matrix.replicateCol Unit v := by
  rw [boundary, col_sub, col_ad, coord_change, col, project_sectionM]

theorem fixed_iff (X : Matrix n n S) :
    project e X ∈ Fixed (fun a : H => (representation e H a).val) S ↔
      ∀ a : H, Congr (ad (inclusion H (algebraMap R S) a) X) X := by
  change (∀ a : H, (CoeffRep (representation e H) S a).val *ᵥ project e X = project e X) ↔ _
  simp only [coord_change, action_vec_project, project_eq_iff]

variable {F : Type*} [Field F] [Algebra R F]

theorem passes_boundaries (v : Idx e → F) :
    Passes (rows e t H) (fun a => (CoeffRep (representation e H) F a).val *
      Matrix.replicateCol Unit v - Matrix.replicateCol Unit v) := by
  simp_rw [← col_boundary]
  apply (passes_iff e t _).mpr
  intro i a ha k l
  have hd : (inclusion H (algebraMap R F) a).val =
      diagonal (fun j => if j = i then algebraMap R F (1+t) else 1) := by
    change a.val.val.map (algebraMap R F) = _
    rw [ha, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_single]
    ext p q
    by_cases hpq : p = q
    · subst q
      by_cases hpi : p = i
      · subst p; simp
      · simp [hpi, Ne.symm hpi]
    · rw [Matrix.add_apply, Matrix.one_apply_ne hpq, diagonal_apply_ne _ hpq,
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hpq (h.1.symm.trans h.2)), add_zero]
  simp only [boundary, Matrix.sub_apply, ad_diag hd, div_self (diag_ne hd k),
    div_self (diag_ne hd l), one_mul, sub_self]

end NewProof.Diagonal
