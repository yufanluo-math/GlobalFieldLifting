module

public import GlobalProof.TargetField

@[expose] public section


/-!
# Local lifts with one global determinant on a function field

The only approximation input is for quadratic characters when p = 2.
At primes added to the initial support by that character the residual
representation is unramified. The preselected residue extension supplies
the Frobenius eigenvalue used in the local lift there.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix IsLocalRing IsDiscreteValuationRing NewProof.Graded
open NewProof.Local (LiftAt signedDet signedDet_apply new_dyadic_prime sign_values signCast fourth_of_primitive)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
variable {K : Type} [Field K] {p : ℕ} {S : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)

/-- Surjectivity of restriction on quadratic characters at S. In
characteristic different from 2 this is the square-class form of weak
approximation. No restriction on ramification outside S is imposed. -/
def QuadraticApproximation (S : Finset (FinPrime K)) : Prop :=
  ∀ s : ∀ v : S, D (base v.val) →* ℤˣ, (∀ v, IsLocallyConstant (s v)) →
    ∃ χ : Γ →* ℤˣ, IsLocallyConstant χ ∧ ∀ v : S, χ.comp (D (base v.val)).subtype = s v

theorem choose_sign (hq : p = 2 → QuadraticApproximation S)
    (s : ∀ v : S, D (base v.val) →* ℤˣ)
    (hs : ∀ v, IsLocallyConstant (s v)) (ho : ∀ v, p ≠ 2 → s v = 1) :
    ∃ χ : Γ →* ℤˣ, IsLocallyConstant χ ∧ (p ≠ 2 → χ = 1) ∧
      ∀ v : S, χ.comp (D (base v.val)).subtype = s v := by
  by_cases hp : p = 2
  · obtain ⟨χ,hχ,h⟩ := hq hp s hs
    exact ⟨χ,hχ,fun hn => (hn hp).elim,h⟩
  · refine ⟨1,IsLocallyConstant.one,fun _ => rfl,fun v => ?_⟩
    rw [ho v hp]
    rfl

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
  {L : IntermediateField k (AlgebraicClosure k)} {ρ : Gal(AlgebraicClosure K/K) →* GL ι k}
  {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] [IsTopologicalRing R]
  [∀ n, Finite (trunc (maximalIdeal R) n)]

theorem SuitableField.new_target (hL : SuitableField p S ρ L) (M : Frame K)
    (ha : IsLocallyConstant ρ) (hu : M.sites.Supported S ρ)
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    {ξ : Rˣ} {e : ℕ} (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : Fintype.card ι < e) (f : L →+* ResidueField R)
    {χ : Γ →* ℤˣ} (hχ : IsLocallyConstant χ) (v : FinPrime K) (hv : v ∉ S) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k L))).comp ρ
    ∃ σ, LiftAt B (signedDet B t χ) (D (base v)).subtype σ := by
  intro B
  let V := B.comp (D (base v)).subtype
  have hh : I (base v) ≤ V.ker := by
    intro g hg
    have hg' := M.support_iff.mp hu v hv (base v).w (base v).liesOver g hg
    exact (congrArg (GeneralLinearGroup.map (f.comp (algebraMap k L))) hg').trans (map_one _)
  have hl : IsLocallyConstant V :=
    (ha.comp_continuous continuous_subtype_val).comp (GeneralLinearGroup.map (f.comp (algebraMap k L)))
  let χR := (signCast R).comp (χ.comp (D (base v)).subtype)
  have hχR : IsLocallyConstant χR :=
    (hχ.comp_continuous continuous_subtype_val).comp (signCast R)
  obtain ⟨x,y,hy,hxy⟩ := hL.split.extend f (ρ (M.φ (base v)).val)
  obtain ⟨σ,hσ,h⟩ := new_dyadic_prime (M.degree (base v)) hi t ht hξ h2 he hl hh x y hy hxy
    (fun g => sign_values R (χ g.val)) hχR
  exact ⟨σ,hσ,fun g => (h g).1,fun g => (h g).2⟩

variable [CharZero R] [T2Space R] [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem SuitableField.old_targets (hL : SuitableField p S ρ L)
    (hq : p = 2 → QuadraticApproximation S)
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : p = 2 → ∃ (ξ : Rˣ) (s e : ℕ), 0 < s ∧ IsPrimitiveRoot ξ.val (2^(s+1)) ∧
      Irreducible (ξ.val-1) ∧ addVal R 2 = e ∧ Fintype.card ι < e)
    (f : L →+* ResidueField R) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k L))).comp ρ
    ∃ χ : Γ →* ℤˣ, IsLocallyConstant χ ∧ (p ≠ 2 → χ = 1) ∧
      ∀ v : S, ∃ σ, LiftAt B (signedDet B t χ) (D (base v.val)).subtype σ := by
  intro B
  have h2' : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2 + z = 1 := by
    intro h
    obtain ⟨ξ,s,e,hs,hξ,_⟩ := h2 h
    obtain ⟨i,hi⟩ := fourth_of_primitive hs hξ
    obtain ⟨z,hz⟩ := hL.root
    exact ⟨i, f z, hi, by rw [← map_pow,← map_add,hz,map_one]⟩
  choose U s hU hs ho hfin using fun v : S => (hL.away v).integer hi t ht h2' f
  obtain ⟨χ,hχ,hodd,hf⟩ := choose_sign hq s hs ho
  refine ⟨χ,hχ,hodd,fun v => ⟨U v,hU v,fun g => (hfin v g).1,fun g => ?_⟩⟩
  rw [signedDet_apply,show χ ((D (base v.val)).subtype g) = s v g from DFunLike.congr_fun (hf v) g]
  exact (hfin v g).2

/-- Simultaneous local targets with a common determinant, on a nonempty
support containing S and all primes ramified in the sign character. -/
theorem SuitableField.targets (hL : SuitableField p S ρ L) (M : Frame K)
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (ha : IsLocallyConstant ρ) (hS : S.Nonempty) (hu : M.sites.Supported S ρ)
    (hq : p = 2 → QuadraticApproximation S)
    (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : p = 2 → ∃ (ξ : Rˣ) (s e : ℕ), 0 < s ∧ IsPrimitiveRoot ξ.val (2^(s+1)) ∧
      Irreducible (ξ.val-1) ∧ addVal R 2 = e ∧ Fintype.card ι < e)
    (f : L →+* ResidueField R) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k L))).comp ρ
    ∃ (χ : Γ →* ℤˣ) (S₀ : Finset (FinPrime K)), IsLocallyConstant χ ∧
      (p ≠ 2 → χ = 1) ∧ S₀.Nonempty ∧ IsLocallyConstant B ∧ M.sites.Supported S₀ B ∧
      M.sites.Supported S₀ χ ∧
      ∀ v ∈ S₀, ∃ σ : D (base v) →* GL ι R, LiftAt B (signedDet B t χ) (D (base v)).subtype σ := by
  classical
  intro B
  obtain ⟨χ,hχ,ho,hfin⟩ := hL.old_targets hq hi t ht h2 f
  let h := finite_ramification_lc F (ρ:=χ) hχ
  let S₀ := S ∪ h.toFinset
  have hle : S ⊆ S₀ := Finset.subset_union_left
  refine ⟨χ,S₀,hχ,ho,hS.mono hle,ha.comp (GeneralLinearGroup.map (f.comp (algebraMap k L))),?_,?_,?_⟩
  · intro b hb g hg
    exact (congrArg (GeneralLinearGroup.map (f.comp (algebraMap k L)))
      (hu b (fun hv => hb (hle hv)) g hg)).trans (map_one _)
  · apply M.support_iff.mpr
    intro v hv
    by_contra hn
    exact hv (Finset.mem_union.mpr (Or.inr (h.mem_toFinset.mpr hn)))
  · intro v hv
    by_cases hs : v ∈ S
    · exact hfin ⟨v,hs⟩
    have hdy : p = 2 := by
      by_contra hn
      have hr := h.mem_toFinset.mp ((Finset.mem_union.mp hv).resolve_left hs)
      apply hr
      rw [ho hn]
      intro w hw g hg
      rfl
    obtain ⟨ξ,s,e,_,_,hir,hval,hcard⟩ := h2 hdy
    exact hL.new_target M ha hu hi t ht hir hval hcard f hχ v hs

#print axioms choose_sign
#print axioms SuitableField.new_target
#print axioms SuitableField.old_targets
#print axioms SuitableField.targets
end GlobalProof.FF
end
