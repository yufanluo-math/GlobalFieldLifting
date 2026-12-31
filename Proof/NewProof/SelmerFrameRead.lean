module

public import NewProof.SelmerConjugation
public import NewProof.SelmerMatrices
public import NewProof.SelmerLines
public import NewProof.SelmerTate

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reading the tame local condition in the selected integral frame

The two diagonal formulas and the single off-diagonal direction
are exactly the kernel and image in the one-prime comparison.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers
open LiftingAudit.ElementaryRootConjugation LiftingAudit.ElementaryRootJointTests
open LiftingAudit.ElementaryRootSeedTests LiftingAudit.SelmerRootDepthWitness
open NewProof.Local.Frame

variable {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
  {π : R} {j : ℕ} {i c : n}

def diagonalTest (i c : n) (X : Matrix n n R) : R :=
  if Fintype.card n = 2 then X i i else X i i - X c c

lemma diagonal_trace (i c : n) (f : R →+* S) (X : Matrix n n S) :
    (f.mapMatrix (manuscriptPrimalSeed i c) * X).trace = diagonalTest i c X := by
  unfold manuscriptPrimalSeed diagonalTest
  split
  · have e : f.mapMatrix (single i i 1) = single i i 1 := by
      ext a b
      simp [Matrix.single_apply]
    rw [e,Matrix.trace_single_mul,one_smul]
  · have e (u : n) : f.mapMatrix (single u u 1) = single u u 1 := by
      ext a b
      simp [Matrix.single_apply]
    rw [map_sub,e,e,sub_mul,trace_sub,Matrix.trace_single_mul,Matrix.trace_single_mul,
      one_smul,one_smul]

lemma act_special (g : SpecialLinearGroup n R) (X : Matrix n n R) :
    conjugateMatrix g X = act (SpecialLinearGroup.toGL g) X := by
  change g.val * X * g⁻¹.val =
    (SpecialLinearGroup.toGL g).val * X * (SpecialLinearGroup.toGL g)⁻¹.val
  rw [← map_inv]
  rfl

abbrev frameAction (π : R) (j : ℕ) (g : SpecialLinearGroup n R) :=
  act (GeneralLinearGroup.map (principalAdicMk π j) (SpecialLinearGroup.toGL g))

lemma alpha_matrix (g : SpecialLinearGroup n R) (x : TLayer n R π j) :
    alpha π j i c g x = ((principalAdicMk π j).mapMatrix
      (conjugateMatrix g (manuscriptPrimalSeed i c)) * (matrixEquiv π j i x).val).trace := by
  obtain ⟨z,rfl⟩ := layerProjection_surjective (V := principalTraceZero n R) π j x
  rw [matrix_mk,alpha,scalarEval_projection]
  let X := conjugateMatrix g (manuscriptPrimalSeed i c)
  change principalAdicMk π j (X * z.val).trace =
    ((principalAdicMk π j).mapMatrix X * (principalAdicMk π j).mapMatrix z.val).trace
  rw [← map_mul]
  exact AddMonoidHom.map_trace _ _

lemma read_alpha (c : n) (g : SpecialLinearGroup n R) (x : TLayer n R π j)
    (X : Matrix n n (Coeff π j)) (h : (matrixEquiv π j i x).val = frameAction π j g X) :
    alpha π j i c g x = diagonalTest i c X := by
  rw [alpha_matrix,h,act_special,act_map,frameAction,← act_mul,act_trace,diagonal_trace]

lemma read_root (hic : i ≠ c) (g : SpecialLinearGroup n R) (u : Coeff π j) :
    (matrixEquiv π j i (rootLine π j hic g u)).val =
      frameAction π j g (u • single i c 1) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [rootLine,line_mk,matrix_mk]
  change (principalAdicMk π j).mapMatrix (a • conjugateMatrix g (single i c 1)) =
    frameAction π j g (principalAdicMk π j a • single i c 1)
  rw [act_special,← map_smul,act_map]
  apply congrArg (frameAction π j g)
  ext x y
  simp [Matrix.single_apply]
  split <;> simp

lemma line_iff (hic : i ≠ c) (g : SpecialLinearGroup n R) (y : TLayer n R π j)
    (Y : Matrix n n (Coeff π j)) (hy : (matrixEquiv π j i y).val = frameAction π j g Y) :
    y ∈ (rootLine π j hic g).range ↔ ∃ u : Coeff π j, Y = u • single i c 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,(frameAction π j g).injective (hy.symm.trans (read_root hic g u))⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,(matrixEquiv π j i).injective (Subtype.ext ((read_root hic g u).trans hy.symm))⟩

theorem frame_criterion (hic : i ≠ c) (g : SpecialLinearGroup n R) (x y : TLayer n R π j)
    (X Y : Matrix n n (Coeff π j)) (hx : (matrixEquiv π j i x).val = frameAction π j g X)
    (hy : (matrixEquiv π j i y).val = frameAction π j g Y) :
    (x,y) ∈ atTame (alpha π j i c g) (rootLine π j hic g) ↔
      X.trace = 0 ∧ diagonalTest i c X = 0 ∧ ∃ u : Coeff π j, Y = u • single i c 1 := by
  have tr : X.trace = 0 := by
    have h : (matrixEquiv π j i x).val.trace = 0 := (matrixEquiv π j i x).property
    rwa [hx,frameAction,act_trace] at h
  change (alpha π j i c g x = 0 ∧ y ∈ (rootLine π j hic g).range) ↔ _
  rw [read_alpha c g x X hx,line_iff hic g y Y hy,and_iff_right tr]

#print axioms frame_criterion
end NewProof.Selmer
