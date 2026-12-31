module

public import NewProof.LocalTameAt

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One normalized orientation for every finite place, all
prolongations and all p-power levels. The tame presentation and
normality of its wild kernel are conclusions. -/
noncomputable section
namespace NewProof.Local
open GroundTheory.LocalField

theorem compatible_primitive (K : Type) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime] :
    ∃ ζ : ℕ → AlgebraicClosure K, (∀ r, IsPrimitiveRoot (ζ r) (p^r)) ∧
      ∀ r, ζ (r+1)^p = ζ r := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p
  obtain ⟨b,hb,hs⟩ := compatible_roots hp.pos z
  let ζ : ℕ → AlgebraicClosure K
    | 0 => 1
    | r+1 => b r
  refine ⟨ζ,?_,?_⟩
  · rintro (_|r)
    · rw [pow_zero]; exact IsPrimitiveRoot.one
    · change IsPrimitiveRoot (b r) (p^(r+1))
      have he : (b r)^(p^(r+1)) = 1 := by rw [pow_succ,pow_mul,hb,hz.pow_eq_one]
      obtain ⟨n,hn,hn'⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one he)
      apply IsPrimitiveRoot.iff_orderOf.mpr
      have hr : r < n := by
        by_contra! h
        obtain ⟨j,hj⟩ := pow_dvd_pow p h
        apply hz.ne_one hp.one_lt
        rw [← hb r,hj,← hn',pow_mul,pow_orderOf_eq_one,one_pow]
      exact hn'.trans (congrArg (p^·) (by omega))
  · rintro (_|r)
    · change b 0 ^ p = 1
      have he := hb 0
      rw [pow_zero,pow_one] at he
      rw [he,hz.pow_eq_one]
    · exact hs r

variable {K : Type} [Field K] [NumberField K]

theorem degree_one (v : FinPlace K) : ∃ φ, finDegree v φ = Multiplicative.ofAdd 1 := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let : IsSepClosure (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
    IsSepClosure.of_isAlgClosure_of_perfectField _ _
  exact unramifiedDegree_surjective (K:=v.adicCompletion K)
    (Ω:=AlgebraicClosure (v.adicCompletion K)) _

theorem normalized_orientation (p : ℕ) [Fact p.Prime]
    (ζ : ℕ → AlgebraicClosure K) (hζ : ∀ r, IsPrimitiveRoot (ζ r) (p^r))
    (hc : ∀ r, ζ (r+1)^p = ζ r) :
    ∃ (M : Orientation K) (D : M.Presentations p),
      (∀ v h j, (D v h j).W.Normal) ∧ ∀ r, M.NormalizedAt p (p^r) (ζ r) := by
  classical
  choose φ hf using fun v : FinPlace K => degree_one v
  choose τ ht using fun (v : FinPlace K) (hv : ¬ Above p v) j =>
    normalized_at_place v hv (φ v) (hf v) ζ hζ hc j
  let M : Orientation K := {
    φ := φ
    τ := fun v j => if h : Above p v then 1 else τ v h j
    degree := hf
    mem := by
      intro v j
      split
      · exact (finInertia v).one_mem
      · exact (ht v ‹_› j).1 }
  have he (v : FinPlace K) (hv : ¬ Above p v) (j : FinEmbedding (AlgebraicClosure K) v) :
      M.τ v j = τ v hv j := dif_neg hv
  have hp (v : FinPlace K) (hv : ¬ Above p v) (j : FinEmbedding (AlgebraicClosure K) v) :
      ∃ D : Presentation (finInertia v) (M.φ v) (M.τ v j) (placeNorm (.inl v)), D.W.Normal := by
    rw [he v hv j]
    exact (ht v hv j).2.1
  choose D hn using hp
  refine ⟨M,D,hn,?_⟩
  intro r v hv j
  rw [he v hv j]
  exact (ht v hv j).2.2 r

#print axioms compatible_primitive
#print axioms normalized_orientation
end NewProof.Local
