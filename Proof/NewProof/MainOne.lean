module

public import NewProof.MainSpectral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! In ranks at most one the scalar Teichmüller lift suffices. -/
noncomputable section
namespace NewProof.Number
open Matrix IsLocalRing NewProof.Local NewProof.Framed NewProof.Tower
open NewProof.Selmer.Number LiftingAudit LiftingCharZero.PadicFixedDeterminant
open NumberField
open scoped Padic Classical MatrixGroups
set_option maxRecDepth 9000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
    {M : Orientation K}
    (u : ∀ v : FinPlace K, FinEmbedding (AlgebraicClosure K) v)
    (l : ∀ w : InfinitePlace K, InfEmbedding (AlgebraicClosure K) w)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ext" => IntermediateField k (AlgebraicClosure k)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}


theorem small_matrix {R : Type} [CommRing R] (U : GL (Fin n) R) (hn : n ≤ 1) :
    Matrix.scalar (Fin n) (GeneralLinearGroup.det U).val = U.val := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl|rfl
  · exact Subsingleton.elim _ _
  · ext i j
    fin_cases i
    fin_cases j
    change Matrix.scalar (Fin 1) U.val.det 0 0 = _
    rw [Matrix.det_fin_one,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
    rfl

variable (p) in
theorem small (hn : n ≤ 1) (ha : IsLocallyConstant ρ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p k) E)
      (_ : Module.Finite (wittBaseField p k) E), SpectralLift u p ρ k (RingHom.id k) E := by
  obtain ⟨z,hz⟩ := root p k 0
  obtain ⟨E,fe,ce,ae,me,⟨V⟩⟩ := layer (L:=k) hz
  let R := O[k,E]
  let ι := V.sec.toRingHom
  let μ := V.teich.comp (GeneralLinearGroup.det.comp (GeneralLinearGroup.map (n:=Fin n) ι))
  let T := (Units.map (Matrix.scalar (Fin n) : R →+* Matrix (Fin n) (Fin n) R).toMonoidHom).comp μ
  let U := T.comp ρ
  have lc : IsLocallyConstant U := ha.comp T
  refine ⟨E,fe,ce,ae,me,V.dvr,V.sec,V.witt,V.complete,V.adic,U,lc.continuous,?_,
    ramification_finite u lc⟩
  intro g
  apply Units.ext
  let A := GeneralLinearGroup.map ι (ρ g)
  let t := GeneralLinearGroup.det A
  change Matrix.map (Matrix.scalar (Fin n) (V.teich t).val) (residue R) = A.val
  rw [← small_matrix A hn]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.map_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
    exact V.teich_red _
  · simp [Matrix.scalar_apply,h]

#print axioms small
end NewProof.Number
end
