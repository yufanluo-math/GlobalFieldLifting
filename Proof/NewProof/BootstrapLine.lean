module

public import NewProof.BootstrapSquare
public import NewProof.BootstrapEval
public import NewProof.RootMatrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integral tame lifts of the two sorts of square-zero roots. The
change of basis is elementary, including in residue characteristic two. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R

variable {I : Ideal R} {q : ℕ}

theorem root_inverse {i l : ι} (hil : i ≠ l) (x : R) :
    (rootGL hil x)⁻¹ = rootGL hil (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  change transvection i l x * transvection i l (-x) = (1 : Matrix ι ι R)
  rw [transvection_mul_transvection_same i l hil,add_neg_cancel]
  simp [transvection]

theorem tilt_conj {i l : ι} (hil : i ≠ l) (x : R) :
    let C := rootGL hil.symm (-1 : R)
    (C * rootGL hil x * C⁻¹).val =
      1 + ((single i i x + single i l x) - (single l i x + single l l x)) := by
  intro C
  have e : C.val * C⁻¹.val = 1 := C.val_inv
  rw [Units.val_mul,Units.val_mul,
    show (rootGL hil x).val = 1 + single i l x from rfl,
    mul_add,mul_one,add_mul,e]
  have ec : C⁻¹.val = 1 + single l i (1:R) := by
    dsimp [C]; rw [root_inverse,neg_neg]; rfl
  rw [ec,show C.val = 1 + single l i (-1:R) from rfl]
  simp only [add_mul,one_mul,mul_add,mul_one,single_mul_single_same,neg_mul]
  simp only [← Matrix.single_neg]
  abel

def Model (I : Ideal R) (h q : ℕ) (A : GL ι (trunc I h)) : Prop :=
  ∃ F T : GL ι R, GeneralLinearGroup.det F = 1 ∧ GeneralLinearGroup.det T = 1 ∧
    F*T*F⁻¹ = T^q ∧ GeneralLinearGroup.map (proj I h) F = 1 ∧
    GeneralLinearGroup.map (proj I h) T = A

namespace Model
variable {A : GL ι (trunc I h)}

theorem one : Model I h q (1 : GL ι (trunc I h)) :=
  ⟨1,1,map_one _,map_one _,by simp,map_one _,map_one _⟩

theorem inv (m : Model I h q A) : Model I h q A⁻¹ := by
  obtain ⟨F,T,hf,ht,e,ef,et⟩ := m
  refine ⟨F,T⁻¹,hf,by rw [map_inv,ht,inv_one],?_,ef,by rw [map_inv,et]⟩
  rw [inv_pow,← e,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem conj (m : Model I h q A) (U : GL ι R) :
    let V := GeneralLinearGroup.map (proj I h) U
    Model I h q (V*A*V⁻¹) := by
  obtain ⟨F,T,hf,ht,e,ef,et⟩ := m
  intro V
  refine ⟨U*F*U⁻¹,U*T*U⁻¹,?_,?_,?_,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,hf,mul_one,mul_inv_cancel]
  · rw [map_mul,map_mul,map_inv,ht,mul_one,mul_inv_cancel]
  · rw [conj_pow,← e,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv]
    simp only [mul_assoc,inv_mul_cancel_left]
  · rw [map_mul,map_mul,map_inv,ef,mul_one,mul_inv_cancel]
  · rw [map_mul,map_mul,map_inv,et]

theorem elementary {i l : ι} (hil : i ≠ l) {a : Rˣ} (ha : a.val^2 = (q:R))
    (ea : umap (proj I h) a = 1) (x : R) :
    Model I h q (GeneralLinearGroup.map (proj I h) (rootGL hil x)) :=
  ⟨scale i l a,rootGL hil x,scale_det i l a,Units.ext (SpecialLinearGroup.transvection hil x).property,
    root_relation hil ha x,scale_trivial i l ea,rfl⟩

theorem root {k : Type} [Field k] (t : k →+* trunc I h) (x : trunc I h)
    (N : ↥(roots ι k)) {a : Rˣ} (ha : a.val^2 = (q:R)) (ea : umap (proj I h) a = 1) :
    Model I h q (line x t N) := by
  obtain ⟨i,l,b,hil,_,e⟩ := N.property
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (x*t b)
  change proj I h y = x*t b at hy
  have m := elementary hil ha ea y
  rcases e with e|e
  · suffices GeneralLinearGroup.map (proj I h) (rootGL hil y) = line x t N by rwa [this] at m
    apply Units.ext
    change (proj I h).mapMatrix (1+single i l y) = _
    simp only [map_add,map_one,line_val,e,RingHom.mapMatrix_apply,Matrix.map_single,
      hy,Matrix.smul_single,smul_eq_mul]
  · let C := rootGL hil.symm (-1:R)
    suffices GeneralLinearGroup.map (proj I h) (C*rootGL hil y*C⁻¹) = line x t N by
      rw [← this,map_mul,map_mul,map_inv]
      exact m.conj C
    apply Units.ext
    change (proj I h).mapMatrix (C*rootGL hil y*C⁻¹).val = _
    rw [show (C*rootGL hil y*C⁻¹).val = _ from tilt_conj hil y,line_val,e,tilted_expand]
    simp only [map_add,map_sub,map_one,RingHom.mapMatrix_apply,Matrix.map_single,hy,
      smul_sub,smul_add,Matrix.smul_single,smul_eq_mul]

#print axioms root
end Model
end NewProof.Bootstrap
end
