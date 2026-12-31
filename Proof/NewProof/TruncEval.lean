module

public import NewProof.TruncRing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Substitution into a nilpotent ideal and its compatibility with
reduction, the residue field and the constant lift. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded MvPolynomial Finset

variable {k D I R : Type} [CommRing k] [CommRing R] {h j n p : ℕ}


theorem alg_ext {f g : Alg D k h →+* R}
    (sc : ∀ x, f (scalar h x) = g (scalar h x))
    (vr : ∀ i, f (var h i) = g (var h i)) : f = g := by
  have e : f.comp (project h) = g.comp (project h) := MvPolynomial.ringHom_ext sc vr
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun e y

theorem eval_nil (f : k →+* R) (g : D → R) (J : Ideal R)
    (hg : ∀ i, g i ∈ J) (nil : J^h = ⊥) :
    ∀ z ∈ (idealOfVars D k)^h, eval₂Hom f g z = 0 := by
  have le : Ideal.map (eval₂Hom f g) (idealOfVars D k) ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change eval₂Hom _ _ _ ∈ J
    rw [eval₂Hom_X']
    exact hg i
  intro z hz
  have mem := Ideal.mem_map_of_mem (eval₂Hom f g) hz
  rw [Ideal.map_pow] at mem
  have hr : eval₂Hom f g z ∈ J^h := (Ideal.pow_right_mono le h) mem
  rwa [nil,Ideal.mem_bot] at hr

def substRing (f : k →+* R) (g : D → R) (J : Ideal R)
    (hg : ∀ i, g i ∈ J) (nil : J^h = ⊥) : Alg D k h →+* R :=
  Ideal.Quotient.lift _ (eval₂Hom f g) (eval_nil f g J hg nil)

variable [DecidableEq I]

def assign (k : Type) [CommRing k] (h : ℕ) (s : Finset I) (a : D × I) : Alg D k h :=
  if a.2 ∈ s then var h a.1 else 0

theorem assign_mem (s : Finset I) (a : D × I) : assign k h s a ∈ aug D k h := by
  unfold assign
  split
  · exact var_mem _
  · exact (aug D k h).zero_mem

def specialize (h : ℕ) (s : Finset I) : Alg (D × I) k h →+* Alg D k h :=
  substRing (scalar h) (assign k h s) (aug D k h) (assign_mem s) (aug_zero _ _ _)

@[simp] theorem spec_scalar (x : k) (s : Finset I) :
    specialize (D := D) h s (scalar h x) = scalar h x :=
  eval₂Hom_C _ _ _

@[simp] theorem spec_var (a : D × I) (s : Finset I) :
    specialize (k := k) h s (var h a) = assign k h s a :=
  eval₂Hom_X' _ _ _

theorem spec_monomial (l : D × I →₀ ℕ) (x : k) (s : Finset I) :
    specialize h s (project h (monomial l x)) =
      scalar h x * l.prod (fun i n => assign k h s i ^ n) :=
  eval₂Hom_monomial _ _ _ _

theorem spec_empty (hh : 1 ≤ h) (x : Alg (D × I) k h) :
    specialize h (∅ : Finset I) x = scalar h (residue hh x) := by
  have e : specialize (D := D) (k := k) h (∅ : Finset I) = (scalar h).comp (residue hh) := by
    apply alg_ext
    · intro a
      change specialize (D := D) h (∅ : Finset I) (scalar h a) = scalar h (residue (D := D × I) hh (scalar h a))
      rw [spec_scalar,res_scalar]
    · intro a; simp [assign]
  exact DFunLike.congr_fun e x

theorem res_spec (hh : 1 ≤ h) (s : Finset I) (x : Alg (D × I) k h) :
    residue hh (specialize h s x) = residue hh x := by
  have e : (residue hh).comp (specialize (D := D) (k := k) h s) = residue hh := by
    apply alg_ext
    · intro a; rw [RingHom.comp_apply,spec_scalar,res_scalar,res_scalar]
    · intro a; simp [assign,apply_ite]
  exact DFunLike.congr_fun e x

omit [DecidableEq I] in
@[simp] theorem red_scalar (le : j ≤ h) (x : k) :
    reduce (D := D) le (scalar h x) = scalar j x := rfl

omit [DecidableEq I] in
@[simp] theorem red_var (le : j ≤ h) (i : D) :
    reduce (k := k) le (var h i) = var j i := rfl

theorem red_spec (le : j ≤ h) (s : Finset I) (x : Alg (D × I) k h) :
    reduce le (specialize h s x) = specialize j s (reduce le x) := by
  have e : (reduce le).comp (specialize (D := D) (k := k) h s) =
      (specialize j s).comp (reduce le) := by
    apply alg_ext
    · intro a
      change reduce le (specialize (D := D) h s (scalar h a)) = specialize j s (reduce le (scalar h a))
      rw [spec_scalar,red_scalar,red_scalar,spec_scalar]
    · intro a; by_cases hz : a.2 ∈ s <;> simp [assign,hz]
  exact DFunLike.congr_fun e x

#print axioms specialize
#print axioms red_spec
end NewProof.Trunc
end
