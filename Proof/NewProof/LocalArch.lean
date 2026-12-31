module

public import NewProof.LocalReal
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.KrullTopology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Absolute Galois groups at both kinds of infinite places. The real
degree calculation follows ARealCompletionHasTheOriginalOddTeichmullerDeterminantLift433. -/
noncomputable section
namespace NewProof.Local
open NumberField Matrix IsLocalRing

variable {K : Type} [Field K] [NumberField K]

abbrev InfGroup (v : InfinitePlace K) := Gal(AlgebraicClosure v.Completion/v.Completion)

theorem closure_degree (v : InfinitePlace K) :
    (v.IsReal → Nat.card (InfGroup v) = 2) ∧ (v.IsComplex → Nat.card (InfGroup v) = 1) := by
  let F := v.Completion
  let L := AlgebraicClosure F
  let : CharZero F := Algebra.charZero_of_charZero K F
  have h (n : ℕ) (hn : 0 < n) (hf : Module.finrank F L = n) : Nat.card (InfGroup v) = n := by
    let : Module.Finite F L := Module.finite_of_finrank_pos (hf.symm ▸ hn)
    exact (IsGalois.card_aut_eq_finrank F L).trans hf
  constructor
  · intro hr
    let : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed,inferInstance⟩
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    let c := IsAlgClosure.equivOfEquiv L ℂ e
    apply h _ (by decide)
    apply Eq.trans _ Complex.finrank_real_complex
    apply Algebra.finrank_eq_of_equiv_equiv e c
    exact RingHom.ext fun x => (IsAlgClosure.equivOfEquiv_algebraMap L ℂ e x).symm
  · intro hc
    let : IsAlgClosure ℂ ℂ := ⟨Complex.isAlgClosed,inferInstance⟩
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let c := IsAlgClosure.equivOfEquiv L ℂ e
    apply h _ (by decide)
    apply Eq.trans _ (Module.finrank_self ℂ)
    apply Algebra.finrank_eq_of_equiv_equiv e c
    exact RingHom.ext fun x => (IsAlgClosure.equivOfEquiv_algebraMap L ℂ e x).symm

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [IsLocalRing R]
  [TopologicalSpace R] [IsAdicComplete (maximalIdeal R) R]
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]

theorem at_infinity (v : InfinitePlace K) (A : InfGroup v →* GL ι (ResidueField R))
    (t : (ResidueField R)ˣ →* Rˣ) (ht : ∀ x, residue R (t x).val = x.val) :
    ∃ (U : InfGroup v →* GL ι R) (s : InfGroup v →* ℤˣ), Continuous U ∧ IsLocallyConstant s ∧
      (p ≠ 2 → s = 1) ∧ ∀ g, GeneralLinearGroup.map (residue R) (U g) = A g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (A g)) * signCast R (s g) := by
  let : CharZero v.Completion := Algebra.charZero_of_charZero K _
  exact archimedean_lift ((v.isReal_or_isComplex.imp (closure_degree v).1
    (closure_degree v).2).symm) A t ht

end NewProof.Local
