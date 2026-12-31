module

public import NewProof.LocalBase

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The enlarged supported set and local targets as used on actual
decomposition subgroups in §§6,8,9. A tag on the chosen local lift at
each place above p is preserved on pullback to its original local group. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain Matrix IsLocalRing GroundTheory.ProfCoh
open IsDiscreteValuationRing NewProof.Graded

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {S : Finset (FinPlace K)}

theorem finite_above : {v : FinPlace K | Above p v}.Finite :=
  (Ring.HasFiniteQuotients.finite_setOfPred_mem (p:𝓞 K)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).preimage
      HeightOneSpectrum.asIdeal_injective.injOn

theorem initial_set {H : Type} [Group H] {A : Gal(Ω/K) →* H}
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (ha : IsLocallyConstant A) :
    ∃ S : Finset (FinPlace K), (∀ v, Above p v → v ∈ S) ∧ ramification j A ⊆ (S : Set _) := by
  let h := (finite_above (p:=p) (K:=K)).union (ramification_finite j ha)
  exact ⟨h.toFinset,fun v hv => h.mem_toFinset.mpr (Or.inl hv),
    fun v hv => h.mem_toFinset.mpr (Or.inr hv)⟩

namespace Orientation
variable {R ι : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [Fintype ι] [DecidableEq ι] (M : Orientation K)

def atChosen (p : ℕ) (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (mark : ∀ v : S, (FinGroup v.val →* GL ι R) → Prop) :
    ∀ v : Place K, ((M.sites Ω).decomp (chosen j l v) →* GL ι R) → Prop
  | .inl v, σ => ∀ h : v ∈ S, Above p v → mark ⟨v,h⟩ (σ.comp (M.finiteEquiv v (j v) 0).toMonoidHom)
  | .inr _, _ => True

omit [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] in
theorem finiteRestrict (v : FinPlace K) (i : FinEmbedding Ω v) (σ : FinGroup v →* GL ι R) :
    (σ.comp (M.finiteEquiv v i 0).symm.toMonoidHom).comp (M.finiteEquiv v i 0).toMonoidHom = σ :=
  MonoidHom.ext fun g => congrArg σ ((M.finiteEquiv v i 0).symm_apply_apply g)

variable {k : Type} [Field k] [CharZero R] [IsAdicComplete (maximalIdeal R) R]
  [IsTopologicalRing R] [T2Space R] [∀ n, Finite (trunc (maximalIdeal R) n)]
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  {E : IntermediateField k (AlgebraicClosure k)} {A : Gal(Ω/K) →* GL ι k}

theorem targets (j : ∀ v : FinPlace K, FinEmbedding Ω v) (hE : SuitableField p S j A E)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (ha : IsLocallyConstant A) (hu : ramification j A ⊆ (S : Set (FinPlace K)))
    (hall : ∀ v : FinPlace K, Above p v → v ∈ S)
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : p = 2 → ∃ (ξ : Rˣ) (s e : ℕ), 0 < s ∧ IsPrimitiveRoot ξ.val (2^(s+1)) ∧
      Irreducible (ξ.val-1) ∧ addVal R 2 = e ∧ Fintype.card ι < e)
    (f : E →+* ResidueField R) (mark : ∀ v : S, (FinGroup v.val →* GL ι R) → Prop) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A
    (∀ v : S, Above p v.val → ∃ U, mark v U ∧
      LiftAt B (t.comp (GeneralLinearGroup.det.comp B)) (atFin (j v.val)) U) →
    ∃ (χ : Gal(Ω/K) →* ℤˣ) (hc : IsLocallyConstant χ),
      let S₀ := allPlaces (enlarged S j hc)
      (p ≠ 2 → χ = 1) ∧ (∀ v, Above p v → χ.comp (atFin (j v)) = 1) ∧
      ContainsRequired p S₀ ∧ IsLocallyConstant B ∧ (M.sites Ω).Supported S₀ B ∧
      (M.sites Ω).Supported S₀ χ ∧
      ∀ v ∈ S₀, ∃ σ : (M.sites Ω).decomp (chosen j l v) →* GL ι R,
        M.atChosen p j l mark v σ ∧
        LiftAt B (signedDet B t χ) ((M.sites Ω).decomp (chosen j l v)).subtype σ := by
  intro B hp
  obtain ⟨χ,hc,ho,hpc,hfin,hinf⟩ := hE.targets l ha hu hi t ht h2 f mark hp
  refine ⟨χ,hc,ho,fun v h => hpc ⟨v,hall v h⟩ h,?_,?_,?_,M.supported_enlarged j hc S,?_⟩
  · exact ⟨fun v hv => inl_allPlaces.mpr (mem_enlarged.mpr (Or.inl (hall v hv))),inr_allPlaces _⟩
  · exact ha.comp (GeneralLinearGroup.map (f.comp (algebraMap k E)))
  · have hA := (M.supported_iff j A (enlarged S j hc)).mpr
      (fun v hv => mem_enlarged.mpr (Or.inl (hu hv)))
    intro b hb g hg
    exact (congrArg (GeneralLinearGroup.map (f.comp (algebraMap k E))) (hA b hb g hg)).trans (map_one _)
  · intro v hv
    cases v with
    | inl v =>
      let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
      obtain ⟨U,hm,hU⟩ := hfin v (mem_enlarged.mp (inl_allPlaces.mp hv))
      refine ⟨U.comp (M.finiteEquiv v (j v) 0).symm.toMonoidHom,?_,
        hU.identify (atFin_injective _) (continuous_decompHom _) rfl⟩
      intro h hv
      exact (congrArg (mark ⟨v,h⟩) (M.finiteRestrict v (j v) U)).mpr (hm h hv)
    | inr w =>
      let : CharZero w.Completion := Algebra.charZero_of_charZero K _
      obtain ⟨U,hU⟩ := hinf w
      exact ⟨_,trivial,hU.identify (atInf_injective _) (continuous_decompHom _) rfl⟩

#print axioms targets

end Orientation
end NewProof.Local
