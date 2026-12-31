module

public import GlobalProof.NormalizeSequence
public import GlobalProof.NormalizeBranch
public import GlobalProof.NormalizeValuation
public import GlobalProof.LocalFrameNormalized

@[expose] public section


/-!
# Common duality and one normalized local Brauer invariant

The local scalar invariants, compatible tame elements and fixed-Frobenius
pairing are deduced from local comparisons, the ordinary Brauer invariant
and finite-module duality with its compact-support trace.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField ValuativeRel
set_option maxRecDepth 12500
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
  (c : Cross K p) (L : ∀ a : Point K, LocalModel a)
  (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)

abbrev Invariants (L : ∀ a : Point K, LocalModel a) :=
  ∀ a : Point K, BrauerAt (L a).F (L a).E →+ RationalCircle

def trace (β : Invariants L) : Scalar.Invariant K := fun a =>
  traceAt (L a).comparison r (β a)

/-- The local invariant in the standard valuation normalization and the
finite-module theorems with that invariant. -/
def Theorems (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) : Prop :=
  ∃ β : Invariants L, (∀ a, Function.Injective (β a)) ∧
    (∀ a, ∀ j : ℕ, 0 < j → UnramifiedRule (β a) (p^j)) ∧
    ∀ (R : Type) [CommRing R], Scalar.Common p (trace L r β) R

/-- One set of comparisons and the duality and Brauer theorems in
one compatible global coordinate system. In the geometric application
these comparisons are the ones associated with the completions. -/
def Standard (K : Type) [Field K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p), Theorems L r

theorem of_model (c : Cross K p) (L : ∀ a : Point K, LocalModel a)
    (th : ∀ r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p, Theorems L r) :
    Standard K p := by
  obtain ⟨s⟩ := rootSequence c
  exact ⟨L,s,th s⟩

include c F₀

theorem arithmetic (M : Frame K)
    (h : ∀ a, (L a).comparison.Normalized r (M.τ a)) (ar : Theorems L r) :
    Scalar.Arithmetic M p := by
  obtain ⟨β,inj,norm,dual⟩ := ar
  refine ⟨trace L r β,dual,?_⟩
  intro j hj
  have hn : p^j ≠ 1 := (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne').ne'
  choose J hi coord u uf ui kum using fun a =>
    at_branch (L a).comparison c r F₀ M j (β a) (inj a) ((norm a j hj).cyclic hn) (h a)
  let I₀ : ScalarInvariants M.sites (Local.cycloDigits K (AlgebraicClosure K) p j) :=
    fun b => J b.1
  refine ⟨I₀,fun b => coord b.1,fun b => hi b.1,?_⟩
  intro b
  refine ⟨u b.1,uf b.1 b.2,fun x hx => ui b.1 x ((imageI_iff b.1 x).mp hx),
    (L b.1).Eˣ,inferInstance,kum b.1 (extended I₀ b) ?_⟩
  intro s
  exact extended_eq I₀ b s.val s.property.1 s.property.2

theorem frame (ar : Theorems L r) : ∃ M : Frame K, Scalar.Arithmetic M p := by
  obtain ⟨M,h⟩ := normalizedFrame F₀ c L r
  exact ⟨M,arithmetic F₀ c L r M h ar⟩

theorem Standard.frame (h : Standard K p) : ∃ M : Frame K, Scalar.Arithmetic M p := by
  obtain ⟨L',r',ar⟩ := h
  exact Normalize.frame F₀ c L' r' ar

#print axioms of_model
#print axioms Standard.frame
#print axioms arithmetic
#print axioms frame
#check Standard.frame
end GlobalProof.FF.Normalize
end
