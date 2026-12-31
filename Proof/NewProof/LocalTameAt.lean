module

public import NewProof.LocalSimultaneousGenerator
public import NewProof.LocalNormalized
public import NewProof.LocalCyclotomic
public import NewProof.LocalPrimeData
public import GroundTheory.LocalFields.SeparableClosure

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Simultaneous normalization at the completions of an arbitrary
number field, including all embeddings of a fixed global closure. -/
noncomputable section
namespace NewProof.Local
open GroundTheory.LocalField GroundTheory.ProfCoh GroundTheory.Global ValuativeRel
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem unit_at (v : FinPlace K) (hv : ¬ Above p v) : IsUnit (p : 𝒪[v.adicCompletion K]) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
  intro h
  let F := v.adicCompletion K
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  obtain ⟨r,hp,hr⟩ := FiniteField.card 𝓀[F] (ringChar 𝓀[F])
  have hq : ringChar 𝓀[F] ∣ placeNorm (.inl v) := by
    rw [← residue_card,Nat.card_eq_fintype_card,hr]
    exact dvd_pow_self _ r.property.ne'
  have hd := Nat.dvd_gcd ((CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F]) p).mp h) hq
  rw [(norm_coprime v hv).gcd_eq_one] at hd
  exact hp.not_dvd_one hd

theorem normalized_at_place (v : FinPlace K) (hv : ¬ Above p v)
    (φ : FinGroup v) (hφ : finDegree v φ = Multiplicative.ofAdd 1)
    (ζ : ℕ → AlgebraicClosure K) (hζ : ∀ r, IsPrimitiveRoot (ζ r) (p^r))
    (hc : ∀ r, ζ (r+1)^p = ζ r) (j : FinEmbedding (AlgebraicClosure K) v) :
    ∃ τ : FinGroup v, τ ∈ finInertia v ∧
      (∃ D : Presentation (finInertia v) φ τ (placeNorm (.inl v)), D.W.Normal) ∧
      ∀ r, ∃ (a : v.adicCompletion K) (b : AlgebraicClosure (v.adicCompletion K)),
        a ≠ 0 ∧ -WithZero.log (Valued.v a) = 1 ∧
        b^(p^r) = algebraMap _ _ a ∧ τ b = j (ζ r) * b := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let : IsSepClosure (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
    IsSepClosure.of_isAlgClosure_of_perfectField _ _
  let F := v.adicCompletion K
  let A := AlgebraicClosure F
  let : ValuativeRel A := algebraicValuativeRel F A
  let : TopologicalSpace A := algebraicTopology F A
  let : IsValuativeTopology A := algebraicTopology_isValuativeTopology F A
  let : ValuativeExtension F A := algebraicValuativeRel_valuativeExtension F A
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.adicCompletion K]
  obtain ⟨τ,ht,hg,he⟩ := simultaneous_generator (Ω:=A) (unit_at v hv) a ha
    (fun r => j (ζ r)) (fun r => (hζ r).map_of_injective j.injective)
    (fun r => by rw [←map_pow,hc])
  have hi : finInertia v = inertiaGroup F A := ker_unramifiedDegree
  refine ⟨τ,hi.symm ▸ ht,?_,?_⟩
  · rw [hi,← residue_card]
    exact standard_presentation φ τ hφ ht hg
  · intro r
    obtain ⟨b,hb,hs⟩ := he r
    refine ⟨a,b,fun h => ha.ne_zero (Subtype.ext h),?_,hb,hs⟩
    rw [valued_of_irreducible_integer v ha,WithZero.log_exp,neg_neg]

#print axioms normalized_at_place
end NewProof.Local
