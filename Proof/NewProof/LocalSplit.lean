module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One residual Frobenius eigenvalue suffices for a split Jordan summand.
Adapted from the earlier proof project modules
OriginalNilpotentJordanDecomposition,
OneResidualFrobeniusEigenvalueHasAnInvariantPrimarySummandAndComplement433,
OneEigenvalueSplitsTheOriginalFrobeniusIntoItsLiteralTruncatedPolynomialBlocks433,
TheLiteralTruncatedPolynomialBlockHasTheUpperJordanMatrixInDescendingMonomials433,
OneEigenvalueSuppliesAnActualUpperJordanBlockInAFrameOfTheOriginalFrobenius433,
TheOriginalResidualFrobeniusMatrixIntertwinesItsActualUpperJordanBlockByAnInvertibleFrame433. -/
noncomputable section
namespace NewProof.Local

def upperJordan {R : Type*} [CommRing R] (c : R) (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.diagonal (fun _ => c) + Matrix.of (fun i j => if j.val = i.val + 1 then 1 else 0)

section
open Polynomial
open scoped DirectSum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The literal polynomial quotient underlying the truncated block,
with its usual module structure over the original polynomial ring. -/
abbrev TruncatedPolynomialModule (k : Type*) [Field k] (d : ℕ) :=
  k[X] ⧸ Submodule.span k[X] ({(X : k[X]) ^ d} : Set k[X])

/-- The `k[t]`-module for the actual original nilpotent endomorphism
decomposes into its literal truncated polynomial blocks. Multiplication
by `t` on the left is the original endomorphism itself. -/
theorem nilpotent_original_module_decomposition (N : Module.End k V) {d : ℕ} (hN : N ^ d = 0) :
    ∃ (b : ℕ) (len : Fin b → ℕ),
      Nonempty (Module.AEval' N ≃ₗ[k[X]] ⨁ i : Fin b, TruncatedPolynomialModule k (len i)) := by
  have hT : Module.IsTorsion' (Module.AEval' N) (Submonoid.powers (X : k[X])) :=
    (Submodule.isTorsion'_powers_iff (X : k[X])).mpr fun x => ⟨d, by
      apply (Module.AEval.of k V N).symm.injective
      rw [Module.AEval.of_symm_smul, map_pow, aeval_X, hN, zero_smul, map_zero]⟩
  exact Module.torsion_by_prime_power_decomposition irreducible_X hT
end

section
open Filter

/-- A single eigenvalue suffices to split off a nonzero primary summand.
Both summands are invariant under the original operator. The shift on
the primary summand is nilpotent, so the integral dyadic construction can
choose one of its Jordan blocks and lift the remaining matrix as a whole. -/
theorem primary_component
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (frobenius : Module.End k V) (eigenvalue : k) (eigenvector : V)
    (nonzero : eigenvector ≠ 0) (eigen : frobenius eigenvector = eigenvalue • eigenvector) :
    ∃ e : ℕ,
      let shift := frobenius - eigenvalue • (1 : Module.End k V)
      let primary := LinearMap.ker (shift ^ e)
      let other := LinearMap.range (shift ^ e)
      IsCompl primary other ∧ primary ≠ ⊥ ∧
        (∀ x ∈ primary, frobenius x ∈ primary) ∧
        (∀ x ∈ other, frobenius x ∈ other) ∧
        ∃ nilpotentShift : Module.End k primary, IsNilpotent nilpotentShift ∧
          ∀ x : primary, (nilpotentShift x : V) = frobenius x - eigenvalue • (x : V) := by
  let shift := frobenius - eigenvalue • (1 : Module.End k V)
  obtain ⟨e, positive, complementary⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (LinearMap.eventually_isCompl_ker_pow_range_pow shift)).exists
  let primary := LinearMap.ker (shift ^ e)
  let other := LinearMap.range (shift ^ e)
  have commutes : Commute shift frobenius := by
    change shift * frobenius = frobenius * shift
    ext x
    simp [shift, Module.End.mul_apply]
  have commutePower (x : V) : (shift ^ e) (frobenius x) = frobenius ((shift ^ e) x) := by
    simpa only [Module.End.mul_apply] using
      congrArg (fun f : Module.End k V => f x) (commutes.pow_left e).eq
  have zeroEigen : shift eigenvector = 0 := by
    simp [shift, eigen]
  have eigenIn : eigenvector ∈ primary := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    apply LinearMap.mem_ker.mpr
    rw [pow_succ, Module.End.mul_apply, zeroEigen, map_zero]
  have primaryNonzero : primary ≠ ⊥ := by
    intro h
    have hz : eigenvector ∈ (⊥ : Submodule k V) := h ▸ eigenIn
    exact nonzero (by simpa using hz)
  have invariantPrimary (x : V) (hx : x ∈ primary) : frobenius x ∈ primary := by
    apply LinearMap.mem_ker.mpr
    rw [commutePower, LinearMap.mem_ker.mp hx, map_zero]
  have invariantOther (x : V) (hx : x ∈ other) : frobenius x ∈ other := by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨frobenius y, commutePower y⟩
  have invariantShift (x : V) (hx : x ∈ primary) : shift x ∈ primary := by
    change frobenius x - eigenvalue • x ∈ primary
    exact primary.sub_mem (invariantPrimary x hx) (primary.smul_mem eigenvalue hx)
  let nilpotentShift := shift.restrict invariantShift
  refine ⟨e, complementary, primaryNonzero, invariantPrimary, invariantOther, nilpotentShift, ?_, fun _ => rfl⟩
  refine ⟨e, ?_⟩
  change (shift.restrict invariantShift) ^ e = 0
  rw [Module.End.pow_restrict]
  ext x : 1
  exact Subtype.ext (LinearMap.mem_ker.mp x.property)
end

section
open Polynomial
open scoped DirectSum

/-- The original primary summand decomposes into actual truncated polynomial
blocks. On each block the original Frobenius is multiplication by the root
plus the eigenvalue, and the other primary summands are unnecessary for this
decomposition. At least one of the displayed blocks has positive length. -/
theorem primary_decomposition
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (F : Module.End k V) (c : k) (v : V) (vne : v ≠ 0) (eigen : F v = c • v) :
    ∃ (b : ℕ) (len : Fin b → ℕ) (chosen : Fin b)
      (W : Submodule k V) (Frest : Module.End k W)
      (e : ((∀ i : Fin b, TruncatedPolynomialModule k (len i)) × W) ≃ₗ[k] V),
      0 < len chosen ∧
      ∀ y z, F (e (y,z)) = e ((fun i => (X : k[X]) • y i + c • y i), Frest z) := by
  classical
  obtain ⟨m, complementary, notZero, invariantP, invariantW, N, nilpotent, shifted⟩ :=
    primary_component F c v vne eigen
  let P := LinearMap.ker ((F - c • (1 : Module.End k V)) ^ m)
  let W := LinearMap.range ((F - c • (1 : Module.End k V)) ^ m)
  obtain ⟨q, zeroPow⟩ := nilpotent
  obtain ⟨b, len, ⟨dec⟩⟩ := nilpotent_original_module_decomposition N zeroPow
  let M := fun i : Fin b => TruncatedPolynomialModule k (len i)
  let coord := ((Module.AEval.of k P N).trans (dec.restrictScalars k)).trans
    (DirectSum.linearEquivFunOnFintype k (Fin b) M)
  have actionN (x : P) (i : Fin b) : coord (N x) i = (X : k[X]) • coord x i := by
    have h := dec.map_smul (X : k[X]) (Module.AEval.of k P N x)
    rw [Module.AEval.X_smul_of] at h
    exact congrArg (fun y : (⨁ j : Fin b, M j) => y i) h
  have actionF (x : P) : coord ((F.restrict invariantP) x) =
      fun i => (X : k[X]) • coord x i + c • coord x i := by
    have decomposition : F.restrict invariantP x = N x + c • x := by
      apply Subtype.ext
      change F x = (N x : V) + c • (x : V)
      rw [shifted, sub_add_cancel]
    rw [decomposition, map_add, map_smul]
    funext i
    change coord (N x) i + c • coord x i = _
    rw [actionN]
  have existsBlock : ∃ i : Fin b, 0 < len i := by
    by_contra noBlock
    have allZero (x : P) : coord x = 0 := by
      funext i
      have lengthZero : len i = 0 := Nat.eq_zero_of_not_pos fun hp => noBlock ⟨i,hp⟩
      obtain ⟨f, hf⟩ := Submodule.mkQ_surjective
        (Submodule.span k[X] ({(X : k[X]) ^ len i} : Set k[X])) (coord x i)
      change coord x i = 0
      rw [← hf]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      simp [lengthZero]
    apply notZero
    apply le_antisymm _ bot_le
    intro x hx
    have hx0 : (⟨x,hx⟩ : P) = 0 := coord.injective ((allZero _).trans coord.map_zero.symm)
    simpa using congrArg Subtype.val hx0
  obtain ⟨i, hi⟩ := existsBlock
  let split := Submodule.prodEquivOfIsCompl P W complementary
  let Frest := F.restrict invariantW
  let e := (coord.symm.prodCongr (LinearEquiv.refl k W)).trans split
  refine ⟨b, len, i, W, Frest, e, hi, ?_⟩
  intro y z
  have hleft : F.restrict invariantP (coord.symm y) =
      coord.symm (fun i => (X : k[X]) • y i + c • y i) := by
    apply coord.injective
    rw [actionF, coord.apply_symm_apply, coord.apply_symm_apply]
  change F (((coord.symm y : P) : V) + (z : V)) =
    ((coord.symm (fun i => (X : k[X]) • y i + c • y i) : P) : V) + (Frest z : V)
  rw [map_add, ← hleft]
  rfl
end

section
open Polynomial Module

/-- Reversing the actual monomial order of the literal quotient used in the
PID decomposition gives the upper Jordan block used by the integral lift. -/
theorem truncated_jordan
    (k : Type*) [Field k] (d : ℕ) (c : k) :
    ∃ b : Basis (Fin (d+1)) k (TruncatedPolynomialModule k (d+1)),
      ∀ i j, b.repr ((X : k[X]) • b j + c • b j) i = upperJordan c d i j := by
  classical
  let Q := (X : k[X]) ^ (d + 1)
  let z := AdjoinRoot.root Q
  let ascending : Basis (Fin (d+1)) k (AdjoinRoot Q) :=
    (AdjoinRoot.powerBasis' (show Q.Monic from monic_X_pow _)).basis.reindex
      (finCongr (natDegree_X_pow (R := k) (n := d+1)))
  have monomial (i : Fin (d+1)) : ascending i = z ^ i.val := by
    simp only [ascending, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rfl
  have zeroPow : z ^ (d+1) = 0 := by
    simpa only [Q, z, eval₂_pow, eval₂_X] using AdjoinRoot.eval₂_root Q
  have shift (i j : Fin (d+1)) : ascending.repr (z * ascending j) i =
      if i.val = j.val + 1 then 1 else 0 := by
    rw [monomial, ← pow_succ']
    by_cases h : j.val + 1 < d+1
    · let next : Fin (d+1) := ⟨j.val + 1, h⟩
      change ascending.repr (z ^ next.val) i = _
      rw [← monomial next, Basis.repr_self, Finsupp.single_apply]
      by_cases eq : next = i
      · have valEq : i.val = j.val + 1 := congrArg Fin.val eq.symm
        simp [eq, valEq]
      · have valNe : i.val ≠ j.val + 1 := fun hv => eq (Fin.ext hv.symm)
        simp [eq, valNe]
    · have top : j.val + 1 = d+1 := by omega
      have no : i.val ≠ j.val + 1 := fun hv => i.isLt.ne (hv.trans top)
      rw [if_neg no, top, zeroPow, map_zero, Finsupp.zero_apply]
  have action (x : TruncatedPolynomialModule k (d+1)) :
      (X : k[X]) • x = (z * (show AdjoinRoot Q from x) : AdjoinRoot Q) := by
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (Submodule.span k[X] ({Q} : Set k[X])) x
    change AdjoinRoot.mk Q (X * f) = AdjoinRoot.mk Q X * AdjoinRoot.mk Q f
    exact map_mul (AdjoinRoot.mk Q) _ _
  let descending := ascending.reindex (Fin.revPerm : Fin (d+1) ≃ Fin (d+1))
  have reverseInverse (i : Fin (d+1)) : Fin.revPerm.symm i = Fin.rev i := by
    apply Fin.revPerm.injective
    rw [Equiv.apply_symm_apply]
    change i = (Fin.rev i).rev
    exact (Fin.rev_rev i).symm
  have upper (i j : Fin (d+1)) : descending.repr (z * descending j) i =
      if j.val = i.val + 1 then 1 else 0 := by
    rw [show descending = ascending.reindex Fin.revPerm from rfl, Basis.reindex_apply,
      Basis.repr_reindex_apply, reverseInverse, reverseInverse, shift]
    have condition : (Fin.rev i).val = (Fin.rev j).val + 1 ↔ j.val = i.val + 1 := by
      simp only [Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      omega
    simp only [condition]
  let b : Basis (Fin (d+1)) k (TruncatedPolynomialModule k (d+1)) := descending
  refine ⟨b, fun i j => ?_⟩
  have polynomialEntry : b.repr ((X : k[X]) • b j) i = if j.val = i.val + 1 then 1 else 0 := by
    have partEq := action (b j)
    rw [partEq]
    exact upper i j
  rw [map_add, Finsupp.add_apply, polynomialEntry, map_smul, Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply]
  by_cases equal : i = j
  · subst j
    simp [upperJordan]
  · simp [upperJordan, Matrix.diagonal_apply_ne _ equal, Ne.symm equal]
end

section
open Polynomial Module Matrix

/-- Choose one upper Jordan block for the original Frobenius in its original
vector space. A single eigenvalue suffices, and the rest of the matrix stays
in the other diagonal block without needing its own eigenvalues. -/
theorem jordan_frame
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (F : Module.End k V) (c : k) (v : V) (vne : v ≠ 0) (eigen : F v = c • v) :
    ∃ (d n : ℕ) (frame : Basis (Fin (d+1) ⊕ Fin n) k V) (rest : Matrix (Fin n) (Fin n) k),
      LinearMap.toMatrix frame frame F = Matrix.fromBlocks (upperJordan c d) 0 0 rest := by
  classical
  obtain ⟨b, len, i, W, FW, decomp, positive, action⟩ :=
    primary_decomposition F c v vne eigen
  obtain ⟨d, lenValue⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  let M := fun j : Fin b => TruncatedPolynomialModule k (len j)
  let Other := ∀ j : {j : Fin b // j ≠ i}, M j.val
  let rightSpace := Other × W
  let cut : (∀ j, M j) ≃ₗ[k] M i × Other :=
    { toEquiv := Equiv.piSplitAt i M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let rearranged := (cut.prodCongr (LinearEquiv.refl k W)).trans
    (LinearEquiv.prodAssoc k (M i) Other W)
  let global := rearranged.symm.trans decomp
  let act (j : Fin b) : Module.End k (M j) :=
    (Algebra.lsmul k k (M j) : k[X] →ₐ[k] Module.End k (M j)) X + c • 1
  let otherAct : Module.End k Other := LinearMap.pi (fun j => (act j.val).comp (LinearMap.proj j))
  let restAct : Module.End k rightSpace := otherAct.prodMap FW
  have reorders (y : (∀ j, M j) × W) :
      rearranged (fun j => act j (y.1 j), FW y.2) =
        (act i (rearranged y).1, restAct (rearranged y).2) := rfl
  have acts (x : M i × rightSpace) :
      F (global x) = global (act i x.1, restAct x.2) := by
    let y := rearranged.symm x
    have hy : rearranged y = x := rearranged.apply_symm_apply x
    change F (decomp y) = decomp (rearranged.symm (act i x.1, restAct x.2))
    calc
      F (decomp y) = decomp (fun j => act j (y.1 j), FW y.2) := action y.1 y.2
      _ = decomp (rearranged.symm (act i x.1, restAct x.2)) := by
        apply congrArg decomp
        apply rearranged.injective
        rw [rearranged.apply_symm_apply, reorders, hy]
  have block : ∃ basis : Basis (Fin (d+1)) k (M i),
      ∀ a b, basis.repr (act i (basis b)) a = upperJordan c d a b := by
    change ∃ basis : Basis (Fin (d+1)) k (TruncatedPolynomialModule k (len i)),
      ∀ a b, basis.repr ((X : k[X]) • basis b + c • basis b) a = _
    rw [lenValue]
    exact truncated_jordan k d c
  obtain ⟨first, firstReads⟩ := block
  let : ∀ j : Fin b, Module.Finite k (M j) := fun j =>
    Module.Finite.of_basis (AdjoinRoot.powerBasis' (monic_X_pow (R := k) (len j))).basis
  let : ∀ j : {j : Fin b // j ≠ i}, Module.Finite k (M j.val) := fun _ => inferInstance
  let right := Module.finBasis k rightSpace
  let product := first.prod right
  let frame := product.map global
  refine ⟨d, Module.finrank k rightSpace, frame, LinearMap.toMatrix right right restAct, ?_⟩
  have reads (x y : Fin (d+1) ⊕ Fin (Module.finrank k rightSpace)) :
      LinearMap.toMatrix frame frame F x y =
        product.repr (act i (product y).1, restAct (product y).2) x := by
    rw [LinearMap.toMatrix_apply]
    change (product.map global).repr (F (global (product y))) x = _
    rw [acts]
    simp
  ext x y
  rw [reads]
  rcases x with x | x <;> rcases y with y | y
  · simpa [product] using firstReads x y
  · simp [product]
  · simp [product]
  · simp [product, LinearMap.toMatrix_apply]
end

section
open Matrix Module
open scoped MatrixGroups

/-- The basis change used for the dyadic local construction is invertible on
the original residual space, and the full complementary matrix is invertible. -/
theorem jordan_split
    {k I : Type*} [Field k] [Fintype I] [DecidableEq I] (A : GL I k) (c : kˣ)
    (v : I → k) (vne : v ≠ 0) (eigen : A.val *ᵥ v = c.val • v) :
    ∃ (d n : ℕ) (indices : I ≃ (Fin (d+1) ⊕ Fin n))
      (frame : GL (Fin (d+1) ⊕ Fin n) k) (rest : GL (Fin n) k),
      Matrix.reindex indices indices A.val * frame.val =
        frame.val * Matrix.fromBlocks (upperJordan c.val d) 0 0 rest.val := by
  classical
  let F := Matrix.toLin' A.val
  obtain ⟨d, n, jordan, complement, block⟩ :=
    jordan_frame F c.val v vne eigen
  let J := Fin (d+1) ⊕ Fin n
  let coordinate := Pi.basisFun k I
  have card : Fintype.card I = Fintype.card J :=
    (Module.finrank_eq_card_basis coordinate).symm.trans (Module.finrank_eq_card_basis jordan)
  let indices := Fintype.equivOfCardEq card
  let same := coordinate.reindex indices
  let U := LinearMap.toMatrix jordan same (LinearMap.id : Module.End k (I → k))
  let Uinv := LinearMap.toMatrix same jordan (LinearMap.id : Module.End k (I → k))
  let frame : GL J k := ⟨U, Uinv, by
    change LinearMap.toMatrix jordan same LinearMap.id * LinearMap.toMatrix same jordan LinearMap.id = 1
    rw [← LinearMap.toMatrix_comp same jordan same,LinearMap.id_comp]
    ext i j; simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm], by
    change LinearMap.toMatrix same jordan LinearMap.id * LinearMap.toMatrix jordan same LinearMap.id = 1
    rw [← LinearMap.toMatrix_comp jordan same jordan,LinearMap.id_comp]
    ext i j; simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]⟩
  have original : LinearMap.toMatrix coordinate coordinate F = A.val := by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' _
  have reindexed : LinearMap.toMatrix same same F = Matrix.reindex indices indices A.val := by
    ext x y
    change (LinearMap.toMatrix (coordinate.reindex indices) (coordinate.reindex indices) F) x y = _
    rw [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply, Matrix.reindex_apply]
    have coordinateEntry := congrArg (fun T : Matrix I I k => T (indices.symm x) (indices.symm y)) original
    rw [LinearMap.toMatrix_apply] at coordinateEntry
    exact coordinateEntry
  let M := Matrix.fromBlocks (upperJordan c.val d) 0 0 complement
  have intertwines : Matrix.reindex indices indices A.val * frame.val = frame.val * M := by
    change Matrix.reindex indices indices A.val * U = U * M
    change LinearMap.toMatrix jordan jordan F = M at block
    rw [← reindexed, ← block, show U = LinearMap.toMatrix jordan same LinearMap.id from rfl,
      ← LinearMap.toMatrix_comp jordan same same, ← LinearMap.toMatrix_comp jordan jordan same]
    simp
  have detEquality : A.val.det = M.det := by
    have equal := congrArg Matrix.det intertwines
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self] at equal
    exact mul_right_cancel₀ (GeneralLinearGroup.det frame).ne_zero (equal.trans (mul_comm _ _))
  have detComplement : IsUnit complement.det := by
    have good : IsUnit M.det := detEquality ▸ (GeneralLinearGroup.det A).isUnit
    rw [show M = Matrix.fromBlocks (upperJordan c.val d) 0 0 complement from rfl,
      Matrix.det_fromBlocks_zero₂₁] at good
    apply isUnit_iff_ne_zero.mpr
    intro zero
    exact (isUnit_iff_ne_zero.mp good) (by rw [zero, mul_zero])
  exact ⟨d, n, indices, frame, GeneralLinearGroup.mk'' _ detComplement, intertwines⟩
end

end NewProof.Local
