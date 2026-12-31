module

public import BufferedIntegralFamilyImage433
public import ReducedContinuousMatrixLatticeFunctions433

@[expose] public section


noncomputable section

namespace LiftingAudit

open IsLocalRing Matrix

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

variable {O I H : Type} [CommRing O] [Fintype I] [DecidableEq I] [Group H]
  (π : O)

local notation "lev" j:arg => principalIntegralMatrixLevel433 (ι := I) π j
local notation "T" R:arg => principalTraceZero I R

/-- Lift the original finite change of frame, with arbitrary determinant,
in the same coefficient ring and at the same seed height. -/
theorem liftTheFiniteSeedConjugator433 [IsLocalRing O] (hπ : π ∈ maximalIdeal O)
    {N : ℕ} (positive : 1 ≤ N) (C : GL I (PrincipalAdicQuotient π N)) :
    ∃ B : GL I O, (lev N) B = C := by
  have hπI : principalAdicIdeal π ≤ maximalIdeal O :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ)
  have hpow : (principalAdicIdeal π) ^ N ≤ principalAdicIdeal π := by
    simpa only [pow_one] using (Ideal.pow_le_pow_right (I := principalAdicIdeal π) positive)
  let toResidue := Ideal.Quotient.factor (hpow.trans hπI)
  choose entries read using fun i j => Ideal.Quotient.mk_surjective (b := C.val i j)
  let X : Matrix I I O := Matrix.of entries
  have reads : (principalAdicMk π N).mapMatrix X = C.val := Matrix.ext read
  have unit : IsUnit (X.det) := by
    apply isUnit_of_map_unit (residue O)
    have unitAtN : IsUnit (principalAdicMk π N X.det) := by
      rw [RingHom.map_det, reads]
      exact (GeneralLinearGroup.det C).isUnit
    exact unitAtN.map toResidue
  exact ⟨GeneralLinearGroup.mk'' X unit, Units.ext reads⟩

def reframeIntegralLocalRepresentation433 (B : GL I O) (ρ : H →* GL I O) : H →* GL I O :=
  (MulAut.conj B).toMonoidHom.comp ρ

def reframeIntegralLocalCochains433 (B : GL I O) : (H → T O) ≃ₗ[O] (H → T O) :=
  LinearEquiv.piCongrRight fun _ =>
    { traceZeroConjugation B with
      map_smul' := by
        intro a X
        apply Subtype.ext
        change B.val * (a • X.val) * (B⁻¹).val = a • (B.val * X.val * (B⁻¹).val)
        rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem reframeIntegralLocalMatrixLevel433 (N : ℕ) (B : GL I O) (ρ : H →* GL I O) (g : H) :
    (lev N) (reframeIntegralLocalRepresentation433 B ρ g) =
      (lev N) B * (lev N) (ρ g) * ((lev N) B)⁻¹ := by
  change (lev N) (B * ρ g * B⁻¹) = _
  rw [map_mul, map_mul, map_inv]

/-- Integral frame changes commute with each coefficient window and its
relative determinant-one change. The same bound and the same integral
cochain witnesses work in the new seed frame. -/
theorem integralLocalFrameChange_preservesEveryBufferedRealization433
    (B : GL I O) (family : Set (H →* GL I O)) (Z : Submodule O (H → T O))
    (a r : ℕ) (fit : r ≤ a)
    (realizes : bufferedIntegralRealizes433 π family a r fit (reducedLocalMatrixLattice433 π Z r : Set _)) :
    bufferedIntegralRealizes433 π (reframeIntegralLocalRepresentation433 B '' family) a r fit
      (reducedLocalMatrixLattice433 π (Z.map (reframeIntegralLocalCochains433 B).toLinearMap) r : Set _) := by
  rintro _ ⟨σ, mem, rfl⟩ z hz
  change z ∈ (localMatrixLatticeReduction433 π (Z.map (reframeIntegralLocalCochains433 B).toLinearMap) r).range at hz
  obtain ⟨u, hu⟩ := hz
  obtain ⟨v, hv, uv⟩ := u.property
  let low := (lev r) B
  let high := (lev (a + r)) B
  let red := traceZeroMap (principalAdicMk π r) (ι := I)
  let exp := principalTraceZeroExp (ι := I) π a r fit
  have cochain (g : H) : z g = traceZeroConjugation low (red (v g)) := by
    rw [← congrFun hu g]
    change red (u.val g) = _
    rw [← congrFun uv g]
    apply Subtype.ext
    change (principalAdicMk π r).mapMatrix (B.val * (v g).val * (B⁻¹).val) = _
    rw [map_mul, map_mul]
    rfl
  have inZ : (fun g => red (v g)) ∈ (reducedLocalMatrixLattice433 π Z r : Set _) :=
    ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨τ, hτ, eq⟩ := realizes σ mem (fun g => red (v g)) inZ
  refine ⟨reframeIntegralLocalRepresentation433 B τ, ⟨τ, hτ, rfl⟩, ?_⟩
  intro g
  rw [cochain, reframeIntegralLocalMatrixLevel433, reframeIntegralLocalMatrixLevel433]
  have reduce : GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_left r a)) high = low :=
    principalIntegralMatrixLevel_reduce433 π (Nat.le_add_left r a) B
  have cross : high * exp (Multiplicative.ofAdd (red (v g))) =
      exp (Multiplicative.ofAdd (traceZeroConjugation low (red (v g)))) * high := by
    have step := principalMatrixExp_conjugation π a r fit high (red (v g)).val
    rw [reduce] at step
    exact step
  change exp (Multiplicative.ofAdd (traceZeroConjugation low (red (v g)))) *
      (high * (lev (a + r)) (σ g) * high⁻¹) = high * (lev (a + r)) (τ g) * high⁻¹
  rw [← mul_assoc, ← mul_assoc, ← cross, mul_assoc high, eq g]

#print axioms liftTheFiniteSeedConjugator433
#print axioms integralLocalFrameChange_preservesEveryBufferedRealization433

end LiftingAudit
