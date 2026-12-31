module

public import GlobalProof.CurveArithmetic
public import GlobalProof.ProgressionSeed
public import GlobalProof.IntervalCurve
public import GlobalProof.ExactPrimes
public import GlobalProof.Reductions

@[expose] public section


/-!
# Theorem 1.1 by the matrices and the two quotient statements of the revision

The local families and the growth from a single finite approximation
use the same upper bound on the differences of eigenvalues. The
determinant and the coefficient field are unchanged between the two
applications. No cardinality comparison is passed to Proposition 10.1.
-/
-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix IsLocalRing NewProof.Local NewProof.Tower LiftingAudit
open LiftingCharZero.PadicFixedDeterminant NewProof.Framed
open scoped Classical Padic MatrixGroups
set_option maxRecDepth 14000

variable {K k : Type} [Field K] [Field k] [Finite k]
    {p n : ℕ} [Fact p.Prime] [CharP k p]
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}
    [TopologicalSpace k] [DiscreteTopology k]
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)

local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "Ext" => IntermediateField k (AlgebraicClosure k)

/-- The two external arithmetic hypotheses suffice for Proposition 9.4.
No orientation of the local tame generators is an input. -/
theorem proposition_9_4_at_completions (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (cheb : Rosen913A K) (du : DualityAtCompletions F hne)
    (hn : 2 ≤ n) (hc : Continuous ρ) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (δ : Γ →* O[L,E]ˣ),
      letI := V.dvr
      letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
      3 ≤ r+1 ∧ IsPrimitiveRoot V.ζ (p^(r+1)) ∧ V.π.val = (V.ζ - 1 : E) ∧
      O[L,E] = (Algebra.adjoin (WittVector p L) ({V.ζ} : Set E)).toSubring ∧
      Continuous δ ∧ Finite δ.range ∧
      (∀ g, Units.map (residue O[L,E]).toMonoidHom (δ g) =
        GeneralLinearGroup.det (V.residual (algebraMap k L) ρ g)) ∧
      ApproximationsAtCompletions F p V.π (V.residual (algebraMap k L) ρ) δ := by
  have c : Cross K p := ⟨function_char F,hne⟩
  unfold DualityAtCompletions at du
  obtain ⟨M,ar⟩ := (du.reduced c).frame F c
  obtain ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,_,hr,hz,he,ho,cd,fd,rd,U⟩ :=
    proposition_9_4_exact_interval F hne cheb ar hn hc
  let : IsDiscreteValuationRing O[L,E] := V.dvr
  exact ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,hr,hz,he,ho,cd,fd,rd,
    (at_completions_iff F M V.ir V.adic).mp U⟩

/-- The layer and the character of Proposition 9.4 remain fixed. The
local hypotheses in the premise refer to every prolongation. -/
theorem proposition_10_1_at_completions (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (cheb : Rosen913A K) (du : DualityAtCompletions F hne)
    {L E : Type} [Field L] [Finite L] [CharP L p]
    [Field E] [CharZero E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    {r : ℕ} {z : AlgebraicClosure (wittBaseField p L)} (V : Layer p r L z E)
    (hn : 2 ≤ n) :
    letI := V.dvr
    ∀ {A : Γ →* GL (Fin n) (ResidueField O[L,E])} {δ : Γ →* O[L,E]ˣ},
    ApproximationsAtCompletions F p V.π A δ →
    ∃ (S : Finset (FinPrime K)) (U : (Y).group S →* GL (Fin n) O[L,E]),
      S.Nonempty ∧ (∀ v ∉ S, GlobalProof.Unramified A v) ∧
      (∀ v ∉ S, GlobalProof.Unramified δ v) ∧ Continuous U ∧
      (∀ g, GeneralLinearGroup.det (U ((Y).proj S g)) = δ g) ∧
      (∀ g, GeneralLinearGroup.map (residue O[L,E]) (U ((Y).proj S g)) = A g) := by
  intro A δ H
  have c : Cross K p := ⟨function_char F,hne⟩
  unfold DualityAtCompletions at du
  obtain ⟨M,ar⟩ := (du.reduced c).frame F c
  let : IsDiscreteValuationRing O[L,E] := V.dvr
  obtain ⟨S,U,hs,hr,hd,cu,det,red⟩ := proposition_10_1_interval_exact F hne cheb ar V hn
    ((at_completions_iff F M V.ir V.adic).mpr H)
  exact ⟨S,U,hs,M.support_iff.mp hr,M.support_iff.mp hd,cu,det,red⟩

/-- Apply Proposition 9.4 for all sufficiently large heights, then apply
Proposition 10.1 without making any further coefficient extension. -/
theorem curve_1_1_progression (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (cheb : Rosen913A K) (du : DualityAtCompletions F hne)
    (hc : Continuous ρ) : Conclusion p ρ := by
  by_cases hn : n ≤ 1
  · exact one p F hn hc
  have hn' : 2 ≤ n := by omega
  obtain ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,_,_,_,_,_,_,_,H⟩ :=
    proposition_9_4_at_completions F hne cheb du hn' hc
  let : IsDiscreteValuationRing O[L,E] := V.dvr
  obtain ⟨S,U,hS,_,_,cU,_,red⟩ :=
    proposition_10_1_at_completions F hne cheb du V hn' H
  let W := U.comp ((Y).proj S)
  have un : (Y).Supported S W := by
    intro v hv x hx
    unfold W
    rw [MonoidHom.comp_apply,(Y).kill S v hv x hx,map_one]
  have q : SpectralLift p ρ L (algebraMap k L) E :=
    ⟨V.dvr,V.sec,V.witt,V.complete,V.adic,W,cU.comp ((Y).quotient S).continuous,
      red,S,hS,support_all.mp un⟩
  exact q.conclusion

#print axioms proposition_9_4_at_completions
#print axioms proposition_10_1_at_completions
#print axioms curve_1_1_progression
end GlobalProof.FF
end
