module

public import NewProof.DiagonalMatrix
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Free coordinates on matrices modulo scalars

Fix one diagonal entry and subtract it from every diagonal entry. Delete
the resulting zero coordinate. The construction is integral, commutes with
arbitrary changes of coefficient ring and never divides by the matrix size.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n R S : Type*} [DecidableEq n] [CommRing R] [CommRing S] (e : n)

abbrev Idx := {q : n × n // q ≠ (e,e)}

def project : Matrix n n R →ₗ[R] (Idx e → R) where
  toFun X q := X q.val.1 q.val.2 - X e e * (1 : Matrix n n R) q.val.1 q.val.2
  map_add' X Y := by
    funext q
    simp only [Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' c X := by
    funext q
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

def sectionM : (Idx e → R) →ₗ[R] Matrix n n R where
  toFun x := Matrix.of fun i j => if h : (i,j) ≠ (e,e) then x ⟨(i,j),h⟩ else 0
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem project_apply (X : Matrix n n R) (q : Idx e) :
    project e X q = X q.val.1 q.val.2 - X e e * (1 : Matrix n n R) q.val.1 q.val.2 := rfl

theorem sectionM_apply (x : Idx e → R) (i j : n) :
    sectionM e x i j = if h : (i,j) ≠ (e,e) then x ⟨(i,j),h⟩ else 0 := rfl

@[simp] theorem project_sectionM (x : Idx e → R) : project e (sectionM e x) = x := by
  funext q
  rw [project_apply, sectionM_apply, sectionM_apply, dif_pos q.prop]
  simp

theorem sectionM_project (X : Matrix n n R) : Congr (sectionM e (project e X)) X := by
  refine ⟨-X e e, ?_⟩
  ext i j
  rw [sectionM_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [project_apply]
    simp only
    ring
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (not_ne_iff.mp h)
    simp

theorem project_eq_iff {X Y : Matrix n n R} : project e X = project e Y ↔ Congr X Y := by
  constructor
  · intro h
    exact (sectionM_project e X).symm.trans
      ((Congr.of_eq (congrArg (sectionM e) h)).trans (sectionM_project e Y))
  · rintro ⟨c, rfl⟩
    funext q
    simp only [project_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    ring

theorem project_change (r : R →+* S) (X : Matrix n n R) :
    project e (X.map r) = r ∘ project e X := by
  funext q
  simp only [Function.comp_apply, project_apply, Matrix.map_apply, map_sub, map_mul,
    Matrix.one_apply, apply_ite r, map_one, map_zero]

theorem sectionM_change (r : R →+* S) (x : Idx e → R) :
    (sectionM e x).map r = sectionM e (r ∘ x) := by
  ext i j
  simp only [Matrix.map_apply, sectionM_apply]
  split_ifs <;> simp

variable [Fintype n]

def coordinateAction (A : GL n R) : (Idx e → R) →ₗ[R] (Idx e → R) where
  toFun x := project e (ad A (sectionM e x))
  map_add' x y := by rw [map_add, ad_add, map_add]
  map_smul' c x := by rw [map_smul, ad_smul, map_smul]; rfl

theorem act_project (A : GL n R) (X : Matrix n n R) :
    coordinateAction e A (project e X) = project e (ad A X) :=
  (project_eq_iff e).mpr ((sectionM_project e X).ad_apply A)

def actionMatrix : GL n R →* Matrix (Idx e) (Idx e) R where
  toFun A := LinearMap.toMatrix' (coordinateAction e A)
  map_one' := by
    have he : coordinateAction e (1 : GL n R) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change project e (ad 1 (sectionM e x)) = x
      rw [ad_one, project_sectionM]
    rw [he, LinearMap.toMatrix'_id]
  map_mul' A B := by
    have he : coordinateAction e (A*B) =
        (coordinateAction e A).comp (coordinateAction e B) := by
      apply LinearMap.ext
      intro x
      change project e (ad (A*B) (sectionM e x)) =
        coordinateAction e A (project e (ad B (sectionM e x)))
      rw [act_project, ad_mul]
    rw [he, LinearMap.toMatrix'_comp]

def action : GL n R →* GL (Idx e) R := (actionMatrix e).toHomUnits

theorem action_apply (A : GL n R) (q p : Idx e) :
    (action e A).val q p =
      project e (ad A (sectionM e (Pi.single p 1))) q :=
  LinearMap.toMatrix'_apply _ _ _

theorem action_vec (A : GL n R) (x : Idx e → R) :
    (action e A).val *ᵥ x = project e (ad A (sectionM e x)) :=
  LinearMap.toMatrix'_mulVec (coordinateAction e A) x

theorem action_vec_project (A : GL n R) (X : Matrix n n R) :
    (action e A).val *ᵥ project e X = project e (ad A X) :=
  (action_vec e A _).trans (act_project e A X)

theorem ad_map (r : R →+* S) (A : GL n R) (X : Matrix n n R) :
    (ad A X).map r = ad (GeneralLinearGroup.map r A) (X.map r) := by
  rw [ad, ad, Matrix.map_mul, Matrix.map_mul, ← map_inv]
  rfl

theorem action_map (r : R →+* S) (A : GL n R) :
    GeneralLinearGroup.map r (action e A) = action e (GeneralLinearGroup.map r A) := by
  apply Units.ext
  ext q p
  rw [GeneralLinearGroup.map_apply, action_apply, action_apply]
  have he : r ∘ Pi.single p (1 : R) = Pi.single p (1 : S) := by
    funext k
    simp only [Function.comp_apply, Pi.single_apply, apply_ite r, map_one, map_zero]
  exact (congrFun (project_change e r (ad A (sectionM e (Pi.single p 1)))) q).symm.trans
    (by rw [ad_map, sectionM_change, he])

section Continuity

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [Fintype n] in
theorem continuous_project : Continuous (project (R := R) e) := by
  apply continuous_pi
  intro q
  simp only [project_apply]
  exact (continuous_id.matrix_elem _ _).sub ((continuous_id.matrix_elem _ _).mul continuous_const)

omit [Fintype n] [IsTopologicalRing R] in
theorem continuous_section : Continuous (sectionM (R := R) e) := by
  apply continuous_matrix
  intro i j
  simp only [sectionM_apply]
  by_cases h : (i,j) ≠ (e,e)
  · simp only [dif_pos h]; exact continuous_apply _
  · simp only [dif_neg h]; exact continuous_const

theorem continuous_action : Continuous (action (R := R) e) := by
  have hv : Continuous (fun A : GL n R => (action e A).val) := by
    apply continuous_matrix
    intro q p
    simp only [action_apply, ad]
    exact (continuous_apply q).comp ((continuous_project e).comp
      ((Units.continuous_val.matrix_mul continuous_const).matrix_mul
        (Units.continuous_val.comp continuous_inv)))
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  simpa only [Function.comp_def, map_inv] using hv.comp (continuous_inv (G := GL n R))

end Continuity
end NewProof.Diagonal
