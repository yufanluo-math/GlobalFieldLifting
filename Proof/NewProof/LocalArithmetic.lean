module

public import NewProof.LocalArch
public import NewProof.LocalAt
public import IntegrableNumberFieldQuadraticSignFromTheOriginalLocalCharacters433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The sign and the old places of §4.1 on the absolute Galois group
of a number field. The approximation theorem is applied to the original
local characters and embeddings, on finite completions including all
dyadic ones and on all real places. The marks at the p-adic places are
preserved without changing any matrix entry. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain Matrix IsLocalRing GroundTheory.ProfCoh
open LiftingAudit.NumberField NewProof.Graded

abbrev FinPlace (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

abbrev FinGroup (v : FinPlace K) := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)

def Above (p : ℕ) (v : FinPlace K) : Prop := (p : 𝓞 K) ∈ v.asIdeal

abbrev FinEmbedding (Ω : Type) [Field Ω] [Algebra K Ω] (v : FinPlace K) :=
  Ω →ₐ[K] AlgebraicClosure (v.adicCompletion K)

abbrev InfEmbedding (Ω : Type) [Field Ω] [Algebra K Ω] (w : InfinitePlace K) :=
  Ω →ₐ[K] AlgebraicClosure w.Completion

abbrev atFin {v : FinPlace K} (j : FinEmbedding Ω v) : FinGroup v →* Gal(Ω/K) :=
  decompHom (v.adicCompletion K) j

abbrev atInf {w : InfinitePlace K} (j : InfEmbedding Ω w) : InfGroup w →* Gal(Ω/K) :=
  decompHom w.Completion j

variable {p : ℕ} {S : Finset (FinPlace K)}

theorem choose_sign (j : ∀ v : S, FinEmbedding Ω v.val)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (s : ∀ v : S, FinGroup v.val →* ℤˣ) (u : ∀ w : InfinitePlace K, InfGroup w →* ℤˣ)
    (hs : ∀ v, IsLocallyConstant (s v)) (hu : ∀ w, IsLocallyConstant (u w))
    (hso : ∀ v, p ≠ 2 → s v = 1) (huo : ∀ w, p ≠ 2 → u w = 1) :
    ∃ χ : Gal(Ω/K) →* ℤˣ, IsLocallyConstant χ ∧ (p ≠ 2 → χ = 1) ∧
      (∀ v : S, χ.comp (atFin (j v)) = s v) ∧ ∀ w, χ.comp (atInf (l w)) = u w := by
  classical
  by_cases hp : p = 2
  · let T := Finset.univ.filter (fun w : InfinitePlace K => w.IsReal)
    have real (w : T) : w.val.IsReal := (Finset.mem_filter.mp w.property).2
    obtain ⟨χ,hχ,hf,hr⟩ :=
      theOriginalFiniteAndRealDeterminantSignsExtendToTheGivenNumberFieldClosure433
        S T real j (fun w => l w.val) s (fun w => u w.val) hs (fun w => hu w.val)
    refine ⟨χ,hχ,fun h => (h hp).elim,hf,fun w => ?_⟩
    rcases w.isReal_or_isComplex with hw|hw
    · exact hr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
    · let : Subsingleton (InfGroup w) := (Nat.card_eq_one_iff_unique.mp
        ((closure_degree w).2 hw)).1
      apply MonoidHom.ext
      intro x
      rw [Subsingleton.elim x (1 : InfGroup w),map_one,map_one]
  · refine ⟨1,IsLocallyConstant.one,fun _ => rfl,fun v => ?_,fun w => ?_⟩
    · rw [hso v hp]; rfl
    · rw [huo w hp]; rfl

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [Fact p.Prime]
  [CharP k p]

/-- Select a common residue field for the old primes away from p,
including any prescribed finite extension (e.g. from §3). -/
theorem choose_old_field (j : ∀ v : S, FinEmbedding Ω v.val)
    (tame : ∀ v : S, ¬ Above p v.val → ∃ P : Subgroup (FinGroup v.val),
      P.Normal ∧ TameData P p)
    {A : Gal(Ω/K) →* GL ι k} (ha : IsLocallyConstant A)
    (F : IntermediateField k (AlgebraicClosure k)) [Finite F] :
    ∃ E : IntermediateField k (AlgebraicClosure k), Finite E ∧ F ≤ E ∧
      ∀ v : S, ¬ Above p v.val → AwayLifts p (A.comp (atFin (j v))) E := by
  let J := {v : S // ¬ Above p v.val}
  let H (v : J) := FinGroup v.val.val
  let : ∀ v : J, CompactSpace (H v) := fun v => by
    let : CharZero (v.val.val.adicCompletion K) := Algebra.charZero_of_charZero K _
    exact inferInstanceAs (CompactSpace (FinGroup v.val.val))
  choose P hP using fun v : J => tame v.val v.property
  let : ∀ v : J, (P v).Normal := fun v => (hP v).1
  obtain ⟨E,hE,hF,h⟩ := common_away_field H P (fun v => (hP v).2)
    (fun v => A.comp (atFin (j v.val)))
    (fun v => ha.comp_continuous (continuous_decompHom (j v.val))) F
  exact ⟨E,hE,hF,fun v hv => h ⟨v,hv⟩⟩

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [∀ n, Finite (trunc (maximalIdeal R) n)] [Finite (ResidueField R)] [CharP (ResidueField R) p]

omit [Finite k] [CharP k p] in
theorem old_targets (j : ∀ v : S, FinEmbedding Ω v.val)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (A : Gal(Ω/K) →* GL ι k)
    {E : IntermediateField k (AlgebraicClosure k)}
    (haway : ∀ v : S, ¬ Above p v.val → AwayLifts p (A.comp (atFin (j v))) E)
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2+z = 1)
    (f : E →+* ResidueField R)
    (mark : ∀ v : S, (FinGroup v.val →* GL ι R) → Prop) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A
    (∀ v : S, Above p v.val → ∃ U, mark v U ∧
      LiftAt B (t.comp (GeneralLinearGroup.det.comp B)) (atFin (j v)) U) →
    ∃ χ : Gal(Ω/K) →* ℤˣ, IsLocallyConstant χ ∧ (p ≠ 2 → χ = 1) ∧
      (∀ v : S, Above p v.val → χ.comp (atFin (j v)) = 1) ∧
      (∀ v : S, ∃ U, (Above p v.val → mark v U) ∧
        LiftAt B (signedDet B t χ) (atFin (j v)) U) ∧
      ∀ w, ∃ U, LiftAt B (signedDet B t χ) (atInf (l w)) U := by
  intro B hp
  have finite (v : S) : ∃ (U : FinGroup v.val →* GL ι R) (s : FinGroup v.val →* ℤˣ),
      (Above p v.val → mark v U) ∧ IsLocallyConstant s ∧ (p ≠ 2 → s = 1) ∧
      (Above p v.val → s = 1) ∧ Continuous U ∧ ∀ g,
        GeneralLinearGroup.map (residue R) (U g) = B (atFin (j v) g) ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (B (atFin (j v) g))) *
          signCast R (s g) := by
    by_cases hv : Above p v.val
    · obtain ⟨U,hm,h⟩ := hp v hv
      exact ⟨U,1,fun _ => hm,IsLocallyConstant.one,fun _ => rfl,fun _ => rfl,h.continuous,
        fun g => ⟨h.red g,by rw [MonoidHom.one_apply,map_one,mul_one]; exact h.det g⟩⟩
    · obtain ⟨U,s,hU,hs,hodd,h⟩ := (haway v hv).integer hi t ht h2 f
      exact ⟨U,s,fun h => (hv h).elim,hs,hodd,fun h => (hv h).elim,hU,h⟩
  choose U s hm hs ho ht1 hU hfin using finite
  choose V u hV hu huo hinf using fun w => at_infinity (p:=p) w (B.comp (atInf (l w))) t ht
  obtain ⟨χ,hχ,hodd,hf,hr⟩ := choose_sign j l s u hs hu ho huo
  refine ⟨χ,hχ,hodd,fun v hv => (hf v).trans (ht1 v hv),?_,?_⟩
  · intro v
    refine ⟨U v,hm v,hU v,fun g => (hfin v g).1,fun g => ?_⟩
    rw [signedDet_apply,show χ (atFin (j v) g) = s v g from DFunLike.congr_fun (hf v) g]
    exact (hfin v g).2
  · intro w
    refine ⟨V w,hV w,fun g => (hinf w g).1,fun g => ?_⟩
    rw [signedDet_apply,show χ (atInf (l w) g) = u w g from DFunLike.congr_fun (hr w) g]
    exact (hinf w g).2

end NewProof.Local
