module

public import GlobalProof.Uniform
public import GlobalProof.Prepared
public import NewProof.Proposition94

@[expose] public section


/-!
# Proposition 9.4 over global function fields of characteristic different from p
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open LiftingAudit LiftingCharZero.PadicFixedDeterminant NewProof.Tower
open scoped Padic MatrixGroups
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000

variable {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
    {M : Frame K}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ext" => IntermediateField k (AlgebraicClosure k)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}


theorem proposition_9_4
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (c : Cross K p) {tr : Transitive K} (C : FrobeniusClasses K)
    (ar : DualityInput M tr p)
    (hq : p = 2 → ∀ S : Finset (FinPrime K), QuadraticApproximation S)
    (hn : 2 ≤ n) (ha : IsLocallyConstant ρ) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (δ : Γ →* O[L,E]ˣ),
      letI := V.dvr
      n^2 < Nat.card L ∧ 3 ≤ r+1 ∧ Uniform p M V.π (V.residual (algebraMap k L) ρ) δ := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨L,hL,E,fe,ce,ae,me,r,h,z,V,B,modR,big,win,a⟩ :=
    prepared F₀ c tr (sourceLaw c (M.chebotarev C) ar) hq
      ha (⟨0,by omega⟩ : Fin n)
  let R := O[L,E]
  let : IsDiscreteValuationRing R := V.dvr
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  rw [Fintype.card_fin] at big
  have hcard : n^2 < Nat.card (ResidueField R) := by
    rw [← Nat.card_congr V.sec.toEquiv]
    exact big
  obtain ⟨alg,_,_,_⟩ := ball_scalars (p:=p) (L:=L) (E:=E)
  obtain ⟨δ,H⟩ := anchored_uniform c C ar hn hcard win V.ir V.adic a
  exact ⟨L,hL,E,fe,ce,ae,me,r,z,V,δ,big,B.exponent,H⟩

#print axioms proposition_9_4
end GlobalProof.FF
end
