module

public import GlobalProof.UniformQuotient
public import NewProof.FramedRegular

@[expose] public section


/-!
# Propositions 9.4 and 10.1 on G_{K,S}

The layer, determinant and the residue field extension are chosen before
the length of the local conditions. In Proposition 10.1 every inertia
group outside the one final finite set acts trivially.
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
open NewProof.Framed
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



theorem proposition_9_4_exact [TopologicalSpace k] [DiscreteTopology k]
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (hne : ringChar K ≠ p) (ch : Rosen913A K) (ar : Scalar.Arithmetic M p)
    (hn : 2 ≤ n) (hc : Continuous ρ) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (δ : Γ →* O[L,E]ˣ),
      letI := V.dvr
      letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
      n^2 < Nat.card L ∧ 3 ≤ r+1 ∧ IsPrimitiveRoot V.ζ (p^(r+1)) ∧
      V.π.val = (V.ζ - 1 : E) ∧
      O[L,E] = (Algebra.adjoin (WittVector p L) ({V.ζ} : Set E)).toSubring ∧
      Continuous δ ∧ Finite δ.range ∧
      (∀ g, Units.map (residue O[L,E]).toMonoidHom (δ g) =
        GeneralLinearGroup.det (V.residual (algebraMap k L) ρ g)) ∧
      FiniteApproximations p M V.π (V.residual (algebraMap k L) ρ) δ := by
  have c : Cross K p := ⟨function_char F₀,hne⟩
  have ha := (IsLocallyConstant.of_discrete (id : GL (Fin n) k → GL (Fin n) k)).comp_continuous hc
  obtain ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,big,hr,H⟩ :=
    proposition_9_4 F₀ c (frobeniusClasses F₀ ch) (ar.duality F₀ c (transitive K)) (c.all_signs F₀) hn (ρ:=ρ) ha
  let : IsDiscreteValuationRing O[L,E] := V.dvr
  let : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
  refine ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,big,hr,V.level.1,V.root_eq,?_,
    H.continuous.continuous,H.finite,H.det,uniform_iff.mp H⟩
  rw [← adjoin_root]
  rw [← V.level.2]
  let e := wittFiniteExtension_integerEquiv433 p L E
  ext x
  exact ⟨fun h => (e.symm ⟨x,h⟩).property,fun h => (e ⟨x,h⟩).property⟩


theorem proposition_10_1_exact
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (hne : ringChar K ≠ p) (ch : Rosen913A K) (ar : Scalar.Arithmetic M p)
    {L E : Type} [Field L] [Finite L] [CharP L p]
    [Field E] [CharZero E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    {r : ℕ} {z : AlgebraicClosure (wittBaseField p L)} (V : Layer p r L z E)
    (hn : 2 ≤ n) (big : n^2 < Nat.card L) :
    letI := V.dvr
    ∀ {A : Γ →* GL (Fin n) (ResidueField O[L,E])} {δ : Γ →* O[L,E]ˣ},
      FiniteApproximations p M V.π A δ → OnQuotient M A δ := by
  intro A δ U
  have c : Cross K p := ⟨function_char F₀,hne⟩
  let F := WittFiniteSpectralCarrier433 p L E
  let R := O[L,E]
  let : IsDiscreteValuationRing R := V.dvr
  have H := uniform_iff.mpr U
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  let : CompactSpace R := (NewProof.Framed.compact_proper F V.adic).1
  have hcard : n^2 < Nat.card (ResidueField R) := by
    rw [← Nat.card_congr V.sec.toEquiv]
    exact big
  obtain ⟨alg,fin,inj,_⟩ := ball_scalars (p:=p) (L:=L) (E:=E)
  let : IsFractionRing R F := ball_fraction (p:=p) (L:=L) (E:=E)
  have fixed := proposition_10_1 F F₀ c (transitive K) (frobeniusClasses F₀ ch) (ar.selmerInput R inj) inj
    (show Continuous (algebraMap R F) from continuous_subtype_val) V.ir V.adic hn hcard H
  exact fixed_lift_iff.mp fixed

#print axioms proposition_9_4_exact
#print axioms proposition_10_1_exact
end GlobalProof.FF
end
