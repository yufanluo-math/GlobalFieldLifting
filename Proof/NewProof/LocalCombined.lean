module

public import NewProof.LocalDegree
public import NewProof.LocalEigen

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The coefficient selection and all targets of §4, including the
primes where the selected global quadratic character introduces new
ramification. The mark is an arbitrary property of the literal lift
at the primes over p, e.g. the specified smooth formal chart. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain Matrix IsLocalRing GroundTheory.ProfCoh
open IsDiscreteValuationRing NewProof.Graded

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

/-- Actual support of a representation, through the fixed embeddings. -/
def ramification {H : Type} [Group H] (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (A : Gal(Ω/K) →* H) : Set (FinPlace K) :=
  {v | ¬ finInertia v ≤ (A.comp (atFin (j v))).ker}

variable {p : ℕ} {S : Finset (FinPlace K)} {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]

structure SuitableField (p : ℕ) (S : Finset (FinPlace K))
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (A : Gal(Ω/K) →* GL ι k)
    (E : IntermediateField k (AlgebraicClosure k)) : Prop where
  root : ∃ z : E, z^2+z = 1
  split : SplitMatrices ι (algebraMap k E)
  away : ∀ v : S, ¬ Above p v.val → AwayLifts p (A.comp (atFin (j v.val))) E

theorem choose_suitable_field [Nonempty ι] [Finite k] [Fact p.Prime] [CharP k p]
    (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (tame : ∀ v : S, ¬ Above p v.val → ∃ P : Subgroup (FinGroup v.val),
      P.Normal ∧ TameData P p)
    {A : Gal(Ω/K) →* GL ι k} (ha : IsLocallyConstant A)
    (F : IntermediateField k (AlgebraicClosure k)) [Finite F] :
    ∃ E : IntermediateField k (AlgebraicClosure k), Finite E ∧ F ≤ E ∧
      SuitableField p S j A E := by
  obtain ⟨D,hD,hF,h⟩ := choose_old_field (fun v : S => j v.val) tame ha F
  obtain ⟨E,hE,hDE,hz,hs⟩ := choose_eigen_field ι D
  exact ⟨E,hE,hF.trans hDE,hz,hs,fun v hv => (h v hv).mono hDE⟩

variable {R : Type} [CommRing R] [IsDomain R]

theorem fourth_of_primitive {ξ : Rˣ} {s : ℕ} (hs : 0 < s)
    (hξ : IsPrimitiveRoot ξ.val (2^(s+1))) : ∃ i : Rˣ, i.val^2 = -1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h2 : ξ.val^(2^(a+1)) ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by positivity)
    (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
  have h4 : (ξ.val^(2^(a+1)))^2 = 1 := by rw [← pow_mul, ← pow_succ, hξ.pow_eq_one]
  refine ⟨ξ^(2^a),?_⟩
  rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_succ]
  exact (sq_eq_one_iff.mp h4).resolve_left h2

variable [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] [IsTopologicalRing R]
  [∀ n, Finite (trunc (maximalIdeal R) n)]
  {E : IntermediateField k (AlgebraicClosure k)} {j : ∀ v : FinPlace K, FinEmbedding Ω v}
  {A : Gal(Ω/K) →* GL ι k}

theorem SuitableField.new_target (hE : SuitableField p S j A E)
    (ha : IsLocallyConstant A) (hu : ramification j A ⊆ (S : Set (FinPlace K)))
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    {ξ : Rˣ} {e : ℕ} (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : Fintype.card ι < e) (f : E →+* ResidueField R)
    {χ : Gal(Ω/K) →* ℤˣ} (hχ : IsLocallyConstant χ) (v : FinPlace K) (hv : v ∉ S) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A
    ∃ U, LiftAt B (signedDet B t χ) (atFin (j v)) U := by
  intro B
  let V := B.comp (atFin (j v))
  have hh : finInertia v ≤ (A.comp (atFin (j v))).ker := by
    by_contra h
    exact hv (hu h)
  have hh' : finInertia v ≤ V.ker := by
    intro g hg
    exact (congrArg (GeneralLinearGroup.map (f.comp (algebraMap k E)))
      (show A (atFin (j v) g) = 1 from hh hg)).trans (map_one _)
  have hl : IsLocallyConstant V :=
    (ha.comp_continuous (continuous_decompHom (Kv := v.adicCompletion K) (j v))).comp (GeneralLinearGroup.map (f.comp (algebraMap k E)))
  let χR := (signCast R).comp (χ.comp (atFin (j v)))
  have hχR : IsLocallyConstant χR :=
    (hχ.comp_continuous (continuous_decompHom (Kv := v.adicCompletion K) (j v))).comp (signCast R)
  obtain ⟨φ,hφ⟩ := fin_unramified v
  obtain ⟨x,y,hy,hxy⟩ := hE.split.extend f (A (atFin (j v) φ))
  obtain ⟨U,hU,h⟩ := new_dyadic_prime hφ hi t ht hξ h2 he hl hh' x y hy hxy
    (fun g => sign_values R (χ (atFin (j v) g))) hχR
  exact ⟨U,hU,fun g => (h g).1,fun g => (h g).2⟩

variable [Fact p.Prime] [CharZero R] [T2Space R] [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem SuitableField.targets (hE : SuitableField p S j A E)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (ha : IsLocallyConstant A) (hu : ramification j A ⊆ (S : Set (FinPlace K)))
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : p = 2 → ∃ (ξ : Rˣ) (s e : ℕ), 0 < s ∧ IsPrimitiveRoot ξ.val (2^(s+1)) ∧
      Irreducible (ξ.val-1) ∧ addVal R 2 = e ∧ Fintype.card ι < e)
    (f : E →+* ResidueField R) (mark : ∀ v : S, (FinGroup v.val →* GL ι R) → Prop) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A
    (∀ v : S, Above p v.val → ∃ U, mark v U ∧
      LiftAt B (t.comp (GeneralLinearGroup.det.comp B)) (atFin (j v.val)) U) →
    ∃ χ : Gal(Ω/K) →* ℤˣ, IsLocallyConstant χ ∧ (p ≠ 2 → χ = 1) ∧
      (∀ v : S, Above p v.val → χ.comp (atFin (j v.val)) = 1) ∧
      (∀ v ∈ (S : Set (FinPlace K)) ∪ ramification j χ, ∃ U,
        (∀ hv : v ∈ S, Above p v → mark ⟨v,hv⟩ U) ∧
        LiftAt B (signedDet B t χ) (atFin (j v)) U) ∧
      ∀ w, ∃ U, LiftAt B (signedDet B t χ) (atInf (l w)) U := by
  intro B hp
  have h2' : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2 + z = 1 := by
    intro h
    obtain ⟨ξ,s,e,hs,hξ,_⟩ := h2 h
    obtain ⟨i,hi⟩ := fourth_of_primitive hs hξ
    obtain ⟨z,hz⟩ := hE.root
    exact ⟨i, f z, hi, by rw [← map_pow,← map_add,hz,map_one]⟩
  obtain ⟨χ,hχ,ho,hpχ,hfin,hinf⟩ := old_targets (fun v : S => j v.val) l A hE.away hi t ht h2' f mark hp
  refine ⟨χ,hχ,ho,hpχ,?_,hinf⟩
  intro v hv
  by_cases hs : v ∈ S
  · obtain ⟨U,hm,hU⟩ := hfin ⟨v,hs⟩
    exact ⟨U,fun _ => hm,hU⟩
  have hdy : p = 2 := by
    by_contra h
    apply (hv.resolve_left hs)
    rw [ho h]
    intro g _
    rfl
  obtain ⟨ξ,s,e,_,_,hir,hval,hcard⟩ := h2 hdy
  obtain ⟨U,hU⟩ := hE.new_target ha hu hi t ht hir hval hcard f hχ v hs
  exact ⟨U,fun h => (hs h).elim,hU⟩

#print axioms choose_suitable_field
#print axioms SuitableField.targets

end NewProof.Local
