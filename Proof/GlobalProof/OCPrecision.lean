module

public import NewProof.SelmerNumberPrecision
public import GlobalProof.OpenCyclo

@[expose] public section


/-!
# Precision choices on the absolute Galois group of a function field

The openness calculation is applied to the actual joint kernel of
the residual representation and determinant label. This supplies the
required norm without assuming any cyclotomic image condition.
-/

noncomputable section
namespace GlobalProof
open NewProof NewProof.Selmer.Triples
open Matrix IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 8500

variable (F : Type) [Field F] [Finite F] {K R E D n : Type} [Field K]
  [Algebra (RatFunc F) K] [FunctionField F K] [CommRing R]
  [IsDomain R] [IsDiscreteValuationRing R] [Group D] [TopologicalSpace D] [DiscreteTopology D]
  {p : ℕ} [Fact p.Prime] {π : R}

include F

local notation "Γ" => Gal(AlgebraicClosure K/K)

lemma ff_eventual_norm [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime] (hne : ringChar K ≠ p)
    (P : Γ →* GL n (ResidueField R)) (d : Γ →* D)
    (hP : IsLocallyConstant (P : Γ → GL n (ResidueField R))) (hd : Continuous d) :
    EventualNorm (P.prod (d.prod (Cyclotomic.epsilon p K))).range := by
  have hd' := (IsLocallyConstant.of_discrete (id : D → D)).comp_continuous hd
  obtain ⟨m,hm⟩ := deep_value_in_kernel p F K hne (P.prod d) (hP.prodMk hd')
  refine ⟨m,fun a ha => ?_⟩
  obtain ⟨g,hg,hu⟩ := hm a ha
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (P g,d g) = (1,1) from hg)
  refine ⟨Cyclotomic.epsilon p K g,⟨g,?_⟩,hu⟩
  change (P g,d g,Cyclotomic.epsilon p K g) = _
  rw [h₁,h₂]

variable [CharZero R] [CharP (ResidueField R) p]

variable [Algebra ℤ_[p] R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] [CompactSpace R] [Finite D] [Fintype (ResidueField R)] [Algebra.IsAlgebraic ℤ_[p] R]
  [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

theorem function_field_precision (hne : ringChar K ≠ p) {m : ℕ} (δ : D →* Rˣ) (hm : 2 ≤ m)
    (card : m ^ 2 < Fintype.card (ResidueField R))
    (hπ : Irreducible π) (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    (P : Γ →* GL (Fin m) (ResidueField R)) (d : Γ →* D)
    (hP : IsLocallyConstant (P : Γ → GL (Fin m) (ResidueField R))) (hd : Continuous d) :
    Nonempty (Precision δ (P.prod (d.prod (Cyclotomic.epsilon p K))).range π
      (⟨0,by omega⟩ : Fin m) ⟨1,by omega⟩) := by
  let : CompactSpace Γ := ag_compact K
  obtain ⟨e,pos,ram⟩ := ramification_index (p := p) hπ
  exact choose_precision δ hm card hπ adic hinj hp hE pos ram P d (Cyclotomic.epsilon p K) hP hd
    (cyclotomicCharacter.continuous p K (AlgebraicClosure K)) (ff_eventual_norm F p hne P d hP hd)

#print axioms ff_eventual_norm
#print axioms function_field_precision
end GlobalProof
