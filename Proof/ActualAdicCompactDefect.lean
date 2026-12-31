module

public import ActualAdicSectionDefect
public import MarkedSectionCorrection

@[expose] public section


/-! Glue the actual finite matrix congruence kernel to the normalized
compact cocycle equations for an arbitrary finite-place localization. -/

noncomputable section

namespace LiftingAudit

open Matrix

section TraceConjugation

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private def traceZeroConjugate (A : GL ι R) (X : principalTraceZero ι R) : principalTraceZero ι R :=
  ⟨A.val * X.val * (A⁻¹).val, by
    change (A.val * X.val * (A⁻¹).val).trace = 0
    have h : (A⁻¹).val * A.val = 1 := A.inv_val
    exact (Matrix.trace_mul_cycle _ _ _).trans (by rw [h, one_mul]; exact X.prop)⟩

def traceZeroConjugation (A : GL ι R) : principalTraceZero ι R ≃+ principalTraceZero ι R where
  toFun := traceZeroConjugate A
  invFun := traceZeroConjugate A⁻¹
  left_inv X := Subtype.ext (by
    have h : (A⁻¹).val * A.val = 1 := A.inv_val
    change (A⁻¹).val * (A.val * X.val * (A⁻¹).val) * (A⁻¹⁻¹).val = X.val
    rw [inv_inv, mul_assoc, mul_assoc (A.val * X.val), h, mul_one,
      ← mul_assoc, h, one_mul])
  right_inv X := Subtype.ext (by
    have h : A.val * (A⁻¹).val = 1 := A.val_inv
    change A.val * ((A⁻¹).val * X.val * (A⁻¹⁻¹).val) * (A⁻¹).val = X.val
    rw [inv_inv, mul_assoc, mul_assoc ((A⁻¹).val * X.val), h, mul_one,
      ← mul_assoc, h, one_mul])
  map_add' X Y := Subtype.ext (by
    change A.val * (X.val + Y.val) * (A⁻¹).val =
      A.val * X.val * (A⁻¹).val + A.val * Y.val * (A⁻¹).val
    rw [mul_add, add_mul])

end TraceConjugation

section Compact

variable {R : Type*} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (m t : ℕ) (ht : t ≤ m)
  {G : Type*} [Group G] (P : G →* GL ι (PrincipalAdicQuotient π m))
  (δ : G →* (PrincipalAdicQuotient π (m + t))ˣ) (s : G → GL ι (PrincipalAdicQuotient π (m + t)))
  (hp : ∀ g, GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_right m t)) (s g) = P g)
  (hd : ∀ g, GeneralLinearGroup.det (s g) = δ g)

local notation "T" => principalTraceZero ι (PrincipalAdicQuotient π t)
local notation "ε" => (principalTraceZeroExp π m t ht)

def principalSectionAction (g : G) : T ≃+ T :=
  traceZeroConjugation (GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_left t m)) (s g))

omit [IsDomain R] [Group G] in
theorem principalSectionAction_conj (g : G) (x : T) :
    s g * insertSectionCoefficient ε x =
      insertSectionCoefficient ε (principalSectionAction π m t s g x) * s g :=
  principalMatrixExp_conjugation π m t ht (s g) x.val

variable {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (loc : ∀ v, L v →* G) (σ : ∀ v, L v →* GL ι (PrincipalAdicQuotient π (m + t)))
  (hpσ : ∀ v x, GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_right m t)) (σ v x) = P (loc v x))
  (hdσ : ∀ v x, GeneralLinearGroup.det (σ v x) = δ (loc v x))

include hπ hp hd hpσ hdσ in
/-- For actual finite-level representations and a normalized section,
the two defects have the compact cocycle identities of the manuscript. -/
theorem exists_actual_normalized_compact_defect (hs : s 1 = 1) :
    ∃ (c : G → G → T) (b : ∀ v, L v → T),
      (∀ g h, s g * s h = insertSectionCoefficient ε (c g h) * s (g * h)) ∧
      (∀ v x, σ v x = insertSectionCoefficient ε (b v x) * s (loc v x)) ∧
      ((∀ g, c 1 g = 0) ∧ (∀ g, c g 1 = 0) ∧ (∀ v, b v 1 = 0)) ∧
      (∀ g h k, principalSectionAction π m t s g (c h k) - c (g * h) k + c g (h * k) - c g h = 0) ∧
      ∀ v x y, sectionOneDifferential (principalSectionAction π m t s ∘ loc v) (b v) x y =
        -c (loc v x) (loc v y) := by
  obtain ⟨c, hc, hc₁, hc₂⟩ := exists_actual_global_defect π hπ m t ht P δ s hp hd hs
  choose b hb using fun v => exists_actual_marking_defect π hπ m t ht P δ s hp hd (loc v) (σ v)
    (hpσ v) (hdσ v) hs
  let act := principalSectionAction π m t s
  have hconj := principalSectionAction_conj π m t ht s
  have hinj := principalTraceZeroExp_injective (ι := ι) π hπ m t ht
  refine ⟨c, b, hc, fun v => (hb v).1, ⟨hc₁, hc₂, fun v => (hb v).2⟩, ?_, ?_⟩
  · exact section_defect_cocycle ε s act hconj c hc hinj
  · intro v
    exact marked_local_differential ε s act hconj c hc (loc v) (σ v) (b v) (hb v).1 hinj

#print axioms exists_actual_normalized_compact_defect

end Compact

end LiftingAudit
