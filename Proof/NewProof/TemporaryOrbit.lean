module

public import NewProof.TemporaryCoefficients
public import NewProof.DiagonalCup
public import NewProof.RootMatrix
public import ElementaryDualRootDetection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A finite list of framed generators for the width kernel

We may use the larger choice of all integral bases and just the exponent
j=0. Over a local ring each scalar is a unit or a difference of units.
A unit multiplying a root is absorbed by a diagonal change of frame.
We apply the integral elementary-orbit theorem before passing to the
finite image at width w.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Diagonal ElementaryDualRootDetection
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    {I : Ideal R} {p a m w : ℕ} {i j : ι}

def vector (I : Ideal R) (w : ℕ) (hij : i ≠ j) (U : GL ι R) : T ι I w :=
  ⟨(proj I w).mapMatrix (ad U (single i j 1)),by
    change ((proj I w).mapMatrix (ad U (single i j 1))).trace = 0
    rw [RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,trace_ad,
      trace_single_eq_of_ne _ _ _ hij,map_zero]⟩

theorem pivot_root (hij : i ≠ j) (u : Rˣ) :
    ad (Trunc.pivot i u) (single i j 1) = u.val • single i j 1 := by
  have h₁ : (Trunc.pivot i u).val * single i j 1 = u.val • single i j 1 := by
    rw [Trunc.pivot_val,add_mul,one_mul,single_mul_single_same,mul_one,
      ← single_add,add_sub_cancel,smul_single,smul_eq_mul,mul_one]
  have h₂ : single i j 1 * (Trunc.pivot i u).val = single i j 1 := by
    rw [Trunc.pivot_val,mul_add,mul_one,single_mul_single_of_ne _ _ _ _ hij.symm,add_zero]
  rw [ad,h₁,Matrix.smul_mul,← h₂,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,
    Units.val_one,Matrix.mul_one,h₂]

theorem scaled_root (hij : i ≠ j) (U : GL ι R) (u : Rˣ) :
    ad (U * Trunc.pivot i u) (single i j 1) = u.val • ad U (single i j 1) := by
  rw [ad_mul,pivot_root hij,ad_smul]

theorem lift_trace (I : Ideal R) (w : ℕ) (i : ι) (X : T ι I w) :
    ∃ Y : Matrix ι ι R, Y.trace = 0 ∧ (proj I w).mapMatrix Y = X.val := by
  choose a ha using fun i j => (show Function.Surjective (proj I w) from
    Ideal.Quotient.mk_surjective) (X.val i j)
  let A := Matrix.of a
  have h : (proj I w).mapMatrix A = X.val := Matrix.ext ha
  have ht : proj I w A.trace = 0 := by
    erw [AddMonoidHom.map_trace (f := (proj I w).toAddMonoidHom)]
    exact (congrArg Matrix.trace h).trans X.property
  refine ⟨A-single i i A.trace,by rw [trace_sub,trace_single_eq_same,sub_self],?_⟩
  rw [map_sub,h,RingHom.mapMatrix_apply,Matrix.map_single,ht,single_zero,sub_zero]

variable [IsLocalRing R]

theorem span_vector (p : ℕ) [Module (ZMod p) (T ι I w)] (hij : i ≠ j) :
    Submodule.span (ZMod p) (Set.range (vector I w hij)) = ⊤ := by
  let W := Submodule.span (ZMod p) (Set.range (vector I w hij))
  let H : AddSubgroup (Matrix ι ι (trunc I w)) :=
    W.toAddSubgroup.map (T ι I w).subtype.toAddMonoidHom
  have hU (U : GL ι R) (u : Rˣ) :
      (proj I w).mapMatrix (u.val • ad U (single i j 1)) ∈ H := by
    rw [← scaled_root hij]
    exact ⟨vector I w hij (U * Trunc.pivot i u),Submodule.subset_span ⟨_,rfl⟩,rfl⟩
  have h (U : GL ι R) (c : R) :
      (proj I w).mapMatrix (c • ad U (single i j 1)) ∈ H := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hc | hc
    · exact hc.unit_spec ▸ hU U hc.unit
    · have he : c = (1:Rˣ).val - hc.unit.val := by rw [hc.unit_spec,Units.val_one,sub_sub_cancel]
      rw [he,sub_smul,map_sub]
      exact H.sub_mem (hU U 1) (hU U hc.unit)
  refine top_unique ?_
  intro X _
  obtain ⟨Y,hY,eY⟩ := lift_trace I w i X
  have hY' : Y ∈ Submodule.span R (elementaryOrbit (single i j 1 : Matrix ι ι R)) := by
    rw [span_elementaryOrbit_eq_traceZero hij]
    exact hY
  have hg : ∀ c : R, (proj I w).mapMatrix (c • Y) ∈ H := by
    clear hY eY
    induction hY' using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨U,rfl⟩ := hM
      intro c
      exact h (SpecialLinearGroup.toGL (ElementaryRootConjugation.word U)) c
    | zero => intro c; rw [smul_zero,map_zero]; exact H.zero_mem
    | add X Y _ _ hx hy =>
      intro c
      rw [smul_add,map_add]
      exact H.add_mem (hx c) (hy c)
    | smul a M _ hm =>
      intro c
      rw [smul_smul]
      exact hm (c*a)
  specialize hg 1
  rw [one_smul,eY] at hg
  obtain ⟨u,hu,e⟩ := hg
  exact (show u = X from Subtype.ext e) ▸ hu

#print axioms span_vector
end NewProof.Temporary
end
