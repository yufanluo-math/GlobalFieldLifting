module

public import NewProof.DiagonalReduction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The diagonal change of basis

Right multiplication by a diagonal matrix corrects the determinant of
the local basis. The correction preserves the marked inertia and all
diagonal tests, including in residue characteristic dividing the rank.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded
variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    {π : R} {u : Rˣ}

theorem marker_principal (hu : u.val = 1+π) (i : n) :
    marker i u ∈ principal (Ideal.span {π}) 1 := by
  rw [mem_principal, marker_val hu,add_sub_cancel_left]
  exact Deep.single _ _ (by rw [pow_one]; exact Ideal.subset_span rfl)

theorem marker_one (i : n) : marker i (1 : Rˣ) = 1 := by
  apply Units.ext
  rw [marker_val (t := 0) (by simp)]
  simp

theorem marker_inverse (i : n) (v : Rˣ) : (marker i v)⁻¹ = marker i v⁻¹ := Units.ext rfl

theorem marker_comm (i : n) (u v : Rˣ) :
    marker i u * marker i v = marker i v * marker i u := by
  apply Units.ext
  change (diagonal fun j => if j = i then u.val else 1) *
      (diagonal fun j => if j = i then v.val else 1) =
      (diagonal fun j => if j = i then v.val else 1) *
      (diagonal fun j => if j = i then u.val else 1)
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

theorem ad_marker_diag (i j : n) (u : Rˣ) (Y : Matrix n n R) :
    ad (marker i u) Y j j = Y j j := by
  change ((diagonal fun a => if a = i then u.val else 1) * Y *
      (diagonal fun a => if a = i then u⁻¹.val else 1)) j j = _
  rw [mul_diagonal,diagonal_mul,mul_right_comm]
  split_ifs <;> simp

def correctBasis (i : n) (g : GL n R) := g * marker i (GeneralLinearGroup.det g)⁻¹

theorem correctBasis_mem (i : n) {g : GL n R} (hg : g ∈ principal (Ideal.span {π}) 1) :
    correctBasis i g ∈ principalSL π := by
  constructor
  · apply Subgroup.mul_mem _ hg
    let q := Ideal.Quotient.mk ((Ideal.span {π})^1)
    have hq : GeneralLinearGroup.map q g = 1 := hg
    have hd := congrArg GeneralLinearGroup.det hq
    rw [GeneralLinearGroup.map_det, map_one] at hd
    change GeneralLinearGroup.map q (marker i (GeneralLinearGroup.det g)⁻¹) = 1
    change Units.map q.toMonoidHom (GeneralLinearGroup.det g) = 1 at hd
    rw [marker_map, map_inv, hd, inv_one, marker_one]
  · change GeneralLinearGroup.det (correctBasis i g) = 1
    rw [correctBasis, map_mul, marker_det, mul_inv_cancel]

theorem correctBasis_conj (i : n) (g : GL n R) (u : Rˣ) :
    (correctBasis i g)⁻¹ * (g * marker i u * g⁻¹) * correctBasis i g = marker i u := by
  unfold correctBasis
  generalize GeneralLinearGroup.det g = v
  rw [_root_.mul_inv_rev]
  calc
    _ = (marker i v⁻¹)⁻¹ * (marker i u * marker i v⁻¹) := by group
    _ = _ := by rw [marker_comm i u, inv_mul_cancel_left]

theorem correctBasis_diag (i j : n) (g : GL n R) (q : R →+* S) (Y : Matrix n n S) :
    ad ((GeneralLinearGroup.map q (correctBasis i g))⁻¹) Y j j =
      ad ((GeneralLinearGroup.map q g)⁻¹) Y j j := by
  rw [correctBasis,map_mul,marker_map,_root_.mul_inv_rev,marker_inverse,ad_mul,ad_marker_diag]

theorem Crossed.local_test {G : Type*} [Group G] {P : G →* GL n R} {q : R →+* S}
    {f : G → Matrix n n S} (hf : Crossed ((GeneralLinearGroup.map q).comp P) f)
    {x y τ : G} {i : n} {g : GL n R} (hx : P x = correctBasis i g)
    (hy : P y = marker i u) (he : x⁻¹*τ = y*x⁻¹)
    (hl : ∀ j l, ad (GeneralLinearGroup.map q g)⁻¹ (f τ) j j =
      ad (GeneralLinearGroup.map q g)⁻¹ (f τ) l l) :
    ∀ j l, f y j j = f y l l := by
  intro j l
  have h := (hf.covariance he).diff j l
  simp only [MonoidHom.comp_apply, map_inv, hx, hy, marker_map,
    Matrix.add_apply, Matrix.sub_apply, ad_marker_diag, sub_self, add_zero,
    correctBasis_diag] at h
  exact sub_eq_zero.mp (h.trans (sub_eq_zero.mpr (hl j l)))

#print axioms Crossed.local_test
end NewProof.Diagonal
