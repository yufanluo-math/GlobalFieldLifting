module

public import PrincipalAdicMatrixKernel
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public section


/-! The congruence defects of a normalized determinant-fixed section and
its markings are actual trace-zero coefficient matrices. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (m t : ℕ) (ht : t ≤ m)

local notation "B" => PrincipalAdicQuotient π t
local notation "C" => PrincipalAdicQuotient π (m + t)
local notation "p" => (principalAdicReduce π (Nat.le_add_right m t))

abbrev principalTraceZero (ι : Type*) [Fintype ι] (R : Type*) [CommRing R] :=
  (Matrix.traceLinearMap ι R R).ker

local notation "T" => principalTraceZero ι B

def principalTraceZeroExp : Multiplicative T →* GL ι C :=
  (principalMatrixExp π m t ht).comp
    ((Matrix.traceLinearMap ι B B).ker.subtype.toAddMonoidHom.toMultiplicative)

local notation "ε" => (principalTraceZeroExp π m t ht)

include hπ in
theorem principalTraceZeroExp_one (x : T) :
    GeneralLinearGroup.map p (ε (Multiplicative.ofAdd x)) = 1 ∧
      GeneralLinearGroup.det (ε (Multiplicative.ofAdd x)) = 1 :=
  ⟨principalMatrixExp_reduces π m t ht x.val,
    (principalMatrixExp_det_iff π m t ht hπ x.val).mpr x.prop⟩

include hπ in
theorem principalTraceZeroExp_injective : Function.Injective (ε : Multiplicative T →* GL ι C) := by
  intro x y h
  change x.toAdd = y.toAdd
  apply Subtype.ext
  exact principalMatrixExp_injective π m t ht hπ h

include hπ in
theorem principalTraceZeroExp_exists (A : GL ι C) (hp : GeneralLinearGroup.map p A = 1)
    (hdet : GeneralLinearGroup.det A = 1) : ∃ x : T, ε (Multiplicative.ofAdd x) = A := by
  obtain ⟨x, hx⟩ := (principalMatrixExp_range π m t ht A).mpr hp
  have htrace : x.toAdd.trace = 0 := (principalMatrixExp_det_iff π m t ht hπ x.toAdd).mp
    ((congrArg GeneralLinearGroup.det hx).trans hdet)
  exact ⟨⟨x.toAdd, htrace⟩, hx⟩

variable {G : Type*} [Group G] (P : G →* GL ι (PrincipalAdicQuotient π m))
  (δ : G →* (PrincipalAdicQuotient π (m + t))ˣ) (s : G → GL ι (PrincipalAdicQuotient π (m + t)))
  (hp : ∀ g, GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_right m t)) (s g) = P g)
  (hd : ∀ g, GeneralLinearGroup.det (s g) = δ g)

include hπ hp hd in
/-- Every global defect is represented by a unique trace-zero matrix in
the literal coefficient quotient. The resulting function is normalized
when the section is normalized. -/
theorem exists_actual_global_defect (hs : s 1 = 1) :
    ∃ c : G → G → T, (∀ g h, s g * s h = ε (Multiplicative.ofAdd (c g h)) * s (g * h)) ∧
      (∀ g, c 1 g = 0) ∧ (∀ g, c g 1 = 0) := by
  have hker (g h : G) : ∃ x : T,
      ε (Multiplicative.ofAdd x) = s g * s h * (s (g * h))⁻¹ := by
    apply principalTraceZeroExp_exists π hπ m t ht
    · simp only [map_mul, map_inv, hp, mul_inv_cancel]
    · simp only [map_mul, map_inv, hd, mul_inv_cancel]
  choose c hc using hker
  have hone : ε (Multiplicative.ofAdd (0 : T)) = 1 := map_one ε
  have hzero (g h : G) (hab : s g * s h * (s (g * h))⁻¹ = 1) : c g h = 0 :=
    congrArg Multiplicative.toAdd (principalTraceZeroExp_injective π hπ m t ht
      ((hc g h).trans (hab.trans hone.symm)))
  refine ⟨c, fun g h => ?_, fun g => hzero 1 g ?_, fun g => hzero g 1 ?_⟩
  · exact (inv_mul_cancel_right (s g * s h) (s (g * h))).symm.trans
      (congrArg (· * s (g * h)) (hc g h)).symm
  · rw [hs, one_mul, one_mul, mul_inv_cancel]
  · rw [hs, mul_one, mul_one, mul_inv_cancel]

variable {U : Type*} [Group U] (loc : U →* G) (σ : U →* GL ι (PrincipalAdicQuotient π (m + t)))
  (hpσ : ∀ x, GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_right m t)) (σ x) = P (loc x))
  (hdσ : ∀ x, GeneralLinearGroup.det (σ x) = δ (loc x))

include hπ hp hd hpσ hdσ in
theorem exists_actual_marking_defect (hs : s 1 = 1) :
    ∃ b : U → T, (∀ x, σ x = ε (Multiplicative.ofAdd (b x)) * s (loc x)) ∧ b 1 = 0 := by
  have hker (x : U) : ∃ y : T, ε (Multiplicative.ofAdd y) = σ x * (s (loc x))⁻¹ := by
    apply principalTraceZeroExp_exists π hπ m t ht
    · simp only [map_mul, map_inv, hp, hpσ, mul_inv_cancel]
    · simp only [map_mul, map_inv, hd, hdσ, mul_inv_cancel]
  choose b hb using hker
  refine ⟨b, fun x => ?_, ?_⟩
  · exact (inv_mul_cancel_right (σ x) (s (loc x))).symm.trans
      (congrArg (· * s (loc x)) (hb x)).symm
  · have hone : ε (Multiplicative.ofAdd (b 1)) = 1 := (hb 1).trans (by rw [map_one, map_one, hs, inv_one, mul_one])
    exact congrArg Multiplicative.toAdd (principalTraceZeroExp_injective π hπ m t ht
      (hone.trans (map_one ε).symm))

#print axioms principalTraceZeroExp_injective
#print axioms principalTraceZeroExp_exists
#print axioms exists_actual_global_defect
#print axioms exists_actual_marking_defect

end LiftingAudit
