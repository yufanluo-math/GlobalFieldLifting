module

public import NewProof.BootstrapLine
public import NewProof.TruncShape

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! After specialization there are two cases for the inertia target.
Either its integral model has determinant one and the auxiliary
character is trivial, or a single coordinate carries the character. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R

variable [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
  [CharP (IsLocalRing.ResidueField R) p] {q : ℕ}


omit [IsLocalRing R] in
theorem pivot_map {S : Type} [CommRing S] (f : R →+* S) (i : ι) (d : Rˣ) :
    GeneralLinearGroup.map f (pivot i d) = pivot i (umap f d) := by
  apply Units.ext
  change f.mapMatrix (1 + single i i (d.val-1)) = _
  rw [map_add,map_one,RingHom.mapMatrix_apply,Matrix.map_single,map_sub,map_one,pivot_val]
  rfl

def pivotHom (i : ι) : Rˣ →* GL ι R where
  toFun := pivot i
  map_one' := pivot_one _
  map_mul' := pivot_mul _

abbrev coord (m : ℕ) : Vec Unit m →* Multiplicative (ZMod m) where
  toFun z := z ()
  map_one' := rfl
  map_mul' _ _ := rfl

namespace Parameters
variable (B : Parameters R π p r h)

def char (B : Parameters R π p r h) : Vec Unit (p^r) →* Rˣ :=
  (cyclic B.zeta B.pow).comp (coord (p^r))

omit [Finite (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p] in
theorem char_axis (i : Unit) : B.char (axis (p^r) i) = B.zeta := by
  cases i
  change cyclic B.zeta B.pow ((axis (p^r) ()) ()) = _
  rw [axis,Pi.mulSingle_eq_same,cyclic_at_one]

theorem put_line (x : Alg Unit κ h) (N : ↥(roots ι κ)) :
    B.put (line x (scalar h) N) = line (B.eval x) B.const N := by
  apply Units.ext
  change B.eval.mapMatrix (1 + x • (scalar h).mapMatrix N.val) = _
  rw [map_add,map_one,line_val]
  congr 1
  ext i j
  exact (map_mul B.eval _ _).trans (congrArg (B.eval x * ·) (B.eval_const (N.val i j)))

theorem put_first (i : Unit) (l : ι) :
    B.put (first B.pos i (.inr l)) = GeneralLinearGroup.map (proj 𝔪 h) (pivot l B.zeta) := by
  cases i
  rw [first,put,pivot_map,put_oneVar,pivot_map]

theorem models (f : ℤ_[p] →+* R) (hq : ∃ n, q = 1 + p^r*n) (u : Shape Unit ι κ h) :
    (u.value (p^r) = 1 ∧ Model 𝔪 h q (B.put (u.inertia B.pos))) ∨
    ∃ i : ι, B.put (u.inertia B.pos) =
      GeneralLinearGroup.map (proj 𝔪 h) (pivot i (B.char (u.value (p^r)))) := by
  obtain ⟨a,ha,ea⟩ := norm_root f B.ram B.exponent hq
  have root (x : Alg Unit κ h) (N : ↥(roots ι κ)) :
      Model 𝔪 h q (B.put (line x (scalar h) N)) := by
    rw [put_line]
    exact Model.root _ _ _ ha ea
  cases u with
  | zero => exact Or.inl ⟨rfl,by rw [Shape.inertia,map_one]; exact Model.one⟩
  | marked i u =>
    cases u with
    | inl N => exact Or.inl ⟨rfl,root (var h i) N⟩
    | inr l =>
      right
      refine ⟨l,?_⟩
      rw [Shape.inertia,put_first,Shape.value,char_axis]
  | extra j hj lt t neg =>
    left
    refine ⟨rfl,?_⟩
    cases neg
    · exact root _ _
    · change Model _ _ _ (B.put ((line _ (scalar h) _)⁻¹))
      rw [map_inv]
      exact (root _ _).inv

omit [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
  [CharP (IsLocalRing.ResidueField R) p] in
theorem lift_matrix (hh : 1 ≤ h) (A : GL ι (trunc 𝔪 h)) :
    ∃ C : GL ι R, GeneralLinearGroup.map (proj 𝔪 h) C = A := by
  choose x hx using fun i j => Ideal.Quotient.mk_surjective (A.val i j)
  let Y := Matrix.of x
  have hy : (proj 𝔪 h).mapMatrix Y = A.val := Matrix.ext hx
  have hu : IsUnit Y := by
    rw [isUnit_iff_isUnit_det,← IsLocalRing.residue_ne_zero_iff_isUnit]
    change res 𝔪 hh (proj 𝔪 h Y.det) ≠ 0
    rw [RingHom.map_det,hy]
    exact (umap (res 𝔪 hh) (GeneralLinearGroup.det A)).ne_zero
  exact ⟨hu.unit,Units.ext hy⟩

#print axioms models
#print axioms lift_matrix
end Parameters
end NewProof.Bootstrap
end
