module

public import GlobalProof.Prop94
public import GlobalProof.Prop101
public import GlobalProof.Conclusion
public import NewProof.MainSpectral

@[expose] public section


/-!
# The higher rank integral lifting argument over a function field
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix IsLocalRing NewProof.Local NewProof.Tower LiftingAudit LiftingCharZero.PadicFixedDeterminant
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic MatrixGroups
open NewProof.Number (Norm norm_extend)
set_option maxRecDepth 11500
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000

variable {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
    {M : Frame K}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ext" => IntermediateField k (AlgebraicClosure k)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}


def SelmerInput (K : Type) [Field K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R],
    Function.Injective (algebraMap ℤ_[p] R) →
      ∃ inv, FFTheorems (GlobalProof.FF.places K) (cyclotomic K (AlgebraicClosure K) p) R inv

theorem higher (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (c : Cross K p) {tr : Transitive K} (C : FrobeniusClasses K)
    (ar : DualityInput M tr p)
    (hq : p = 2 → ∀ S : Finset (FinPrime K), QuadraticApproximation S)
    (laws : SelmerInput K p) (hn : 2 ≤ n) (ha : IsLocallyConstant ρ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (ι : k →+* L)
      (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p L) E)
      (_ : Module.Finite (wittBaseField p L) E), SpectralLift p ρ L ι E := by
  obtain ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,big,_,H⟩ :=
    proposition_9_4 F₀ c C ar hq hn ha
  let F := WittFiniteSpectralCarrier433 p L E
  let R := O[L,E]
  let : IsDiscreteValuationRing R := V.dvr
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  let : CompactSpace R := (NewProof.Framed.compact_proper F V.adic).1
  have hcard : n^2 < Nat.card (ResidueField R) := by
    rw [← Nat.card_congr V.sec.toEquiv]
    exact big
  obtain ⟨alg,fin,inj,_⟩ := ball_scalars (p:=p) (L:=L) (E:=E)
  let : IsFractionRing R F := ball_fraction (p:=p) (L:=L) (E:=E)
  have fixed := proposition_10_1 F F₀ c tr C (laws R inj) inj
    (show Continuous (algebraMap R F) from continuous_subtype_val) V.ir V.adic hn hcard H
  obtain ⟨S,U,hS,hc,hs,_,red⟩ := fixed
  exact ⟨L,inferInstance,fl,inferInstance,algebraMap k L,E,fe,ce,ae,me,
    V.dvr,V.sec,V.witt,V.complete,V.adic,U,hc,red,S,hS,M.support_iff.mp hs⟩

#print axioms higher
end GlobalProof.FF
end
