module

public import NewProof.SelmerSimultaneous

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The two rank-one directions at the auxiliary prime

All coordinates are computed at the same integral frame. In rank two
the primal splitting uses the first diagonal entry, so no division by
two is needed.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers
open LiftingAudit.ElementaryRootConjugation LiftingAudit.ElementaryRootJointTests
open LiftingAudit.ElementaryRootSeedTests LiftingAudit.SelmerRootDepthWitness
open LiftingAudit.ElementaryTraceDualQuotient

variable {R V n : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype n] [DecidableEq n]

def coefficientLine (π : R) (W : ℕ) (x : V) :
    Coeff π W →ₗ[R] PowerLayer (V := V) π W :=
  ((Ideal.span {π} : Ideal R)^W).liftQ
    ((layerProjection π W).comp (LinearMap.toSpanSingleton R V x)) (by
      intro a ha
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
      obtain ⟨b,rfl⟩ := ha
      change layerProjection π W ((π ^ W * b) • x) = 0
      rw [mul_smul,layerProjection_eq_zero_iff]
      exact ⟨b • x,rfl⟩)

lemma line_mk (π : R) (W : ℕ) (x : V) (a : R) :
    coefficientLine π W x (Ideal.Quotient.mk _ a) = layerProjection π W (a • x) := rfl

lemma line_split (π : R) (W : ℕ) {x : V} {f : V →ₗ[R] R} (h : f x = 1)
    (a : Coeff π W) : scalarEval π W f (coefficientLine π W x a) = a := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [line_mk,scalarEval_projection,map_smul,h,smul_eq_mul,mul_one]

lemma trace_product_frame (g : SpecialLinearGroup n R) (A B : Matrix n n R) :
    (conjugateMatrix g A * conjugateMatrix g B).trace = (A*B).trace := by
  have h : (g⁻¹).val * g.val = (1 : Matrix n n R) := congrArg Subtype.val (inv_mul_cancel g)
  have e : conjugateMatrix g A * conjugateMatrix g B = conjugateMatrix g (A*B) := by
    unfold conjugateMatrix
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g⁻¹).val g.val, h, Matrix.one_mul]
  rw [e,trace_conjugate]

variable {i c : n} (hic : i ≠ c) (g : SpecialLinearGroup n R)

include hic in
lemma split_index : ∃ k : n, i ≠ k ∧ (Fintype.card n = 2 ∨ c ≠ k) := by
  by_cases h : Fintype.card n = 2
  · exact ⟨c,hic,Or.inl h⟩
  · by_contra! hn
    have univ : (Finset.univ : Finset n) = {i,c} := by
      ext z
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      by_cases e : i = z
      · exact Or.inl e.symm
      · exact Or.inr (hn z e |>.2.symm)
    apply h
    rw [← Finset.card_univ,univ,Finset.card_pair hic]

include hic in
lemma alpha_one : ∃ X : principalTraceZero n R, primalFrameEvaluation i c g X = 1 := by
  obtain ⟨k,hik,hk⟩ := split_index hic
  let X := (single i i 1 - single k k 1 : Matrix n n R)
  have hX : (conjugateMatrix g X).trace = 0 := by
    rw [trace_conjugate]
    simp [X]
  refine ⟨⟨conjugateMatrix g X,hX⟩,?_⟩
  change (conjugateMatrix g (manuscriptPrimalSeed i c) * conjugateMatrix g X).trace = 1
  rw [trace_product_frame,manuscriptPrimalSeed]
  split
  · rw [Matrix.trace_single_mul]
    simp [X,Ne.symm hik]
  · next h =>
      have hck := hk.resolve_left h
      rw [sub_mul,trace_sub,Matrix.trace_single_mul,Matrix.trace_single_mul]
      simp [X,Ne.symm hik,hic,Ne.symm hck]

def rootLine (π : R) (W : ℕ) (hic : i ≠ c) (g : SpecialLinearGroup n R) :
    Coeff π W →ₗ[R] TLayer n R π W :=
  coefficientLine π W (conjugateRoot hic g)

def alphaSection (π : R) (W : ℕ) (hic : i ≠ c) (g : SpecialLinearGroup n R) :
    Coeff π W →ₗ[R] TLayer n R π W :=
  coefficientLine π W (Classical.choose (alpha_one hic g))

lemma alpha_section (π : R) (W : ℕ) (a : Coeff π W) :
    alpha π W i c g (alphaSection π W hic g a) = a :=
  line_split π W (Classical.choose_spec (alpha_one hic g)) a

def opposite (i c : n) (g : SpecialLinearGroup n R) : DualLattice n R :=
  traceDual (conjugateMatrix g (single c i 1))

lemma opposite_root : opposite i c g (conjugateRoot hic g) = 1 := by
  rw [opposite,traceDual_apply]
  change (conjugateMatrix g (single i c 1) * conjugateMatrix g (single c i 1)).trace = 1
  rw [trace_product_frame,Matrix.trace_single_mul]
  simp

lemma root_injective (π : R) (W : ℕ) : Function.Injective (rootLine π W hic g) :=
  Function.LeftInverse.injective
    (show Function.LeftInverse (scalarEval π W (opposite i c g)) (rootLine π W hic g) from
      line_split π W (opposite_root hic g))

lemma beta_onto (π : R) (W : ℕ) : Function.Surjective (beta π W hic g) := by
  intro a
  refine ⟨coefficientLine π W (opposite i c g) a,?_⟩
  exact line_split π W (f := dualFrameEvaluation
    (LinearEquiv.refl R (DualLattice n R)) hic g) (opposite_root hic g) a

#print axioms alpha_section
#print axioms root_injective
#print axioms beta_onto
end NewProof.Selmer
