module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GlobalProof.Curve
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section


/-!
# A quadratic eigenvector on each decomposition subgroup

The ground field need not be perfect. To apply Galois correspondence,
we pass to the perfect closure, which every automorphism fixes.
-/
noncomputable section
namespace GlobalProof.FF.Quad
open Filter
open scoped Topology

-- The restriction calculation used in GlobalProof.CompactGalois.
private theorem krull_restrict (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (E : IntermediateField K L) :
    Continuous (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis K D
  have ev : ∀ᶠ σ : Gal(L/E) in 𝓝 1, ∀ i, σ (b i : L) = (b i : L) := by
    exact eventually_all.mpr fun i => (gal_eval_lc E (b i : L)).eventually_eq 1
  filter_upwards [ev] with σ hσ
  apply hD
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : L) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq, map_sum]
  simp only [map_smul, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, hσ]

variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K

private theorem separates (H : Subgroup Γ) (hH : IsClosed (H : Set Γ)) (g : Γ) (hg : g ∉ H) :
    ∃ y : Ω, (∀ h ∈ H, h y = y) ∧ g y ≠ y := by
  let E := perfectClosure K Ω
  let : IsGalois E Ω := IsGalois.mk
  let r : Gal(Ω/E) →* Γ := AlgEquiv.restrictScalarsHom K
  have onto : Function.Surjective r := by
    intro a
    have fg : a.toAlgHom.comp E.val = E.val := Subsingleton.elim _ _
    have fixed : ∀ x : E, a.toRingEquiv (algebraMap E Ω x) =
        algebraMap E Ω x := fun x => DFunLike.congr_fun fg x
    exact ⟨AlgEquiv.ofRingEquiv fixed, rfl⟩
  let J := H.comap r
  have hJ : IsClosed (J : Set Gal(Ω/E)) := hH.preimage (krull_restrict K Ω E)
  obtain ⟨a,rfl⟩ := onto g
  have hn : a ∉ (IntermediateField.fixedField J).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField ⟨J,hJ⟩]
    exact hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨y,hy,hny⟩ := hn
  refine ⟨y,?_,hny⟩
  intro h hh
  obtain ⟨b,rfl⟩ := onto h
  exact (IntermediateField.mem_fixedField_iff J y).mp hy b hh

/-- A local sign has a nonzero eigenvector. We need only its square
in the decomposition fixed field, without identifying that field. -/
theorem eigenvector (v : FinPrime K) (s : D (base v) →* ℤˣ) (hs : IsLocallyConstant s) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ g : D (base v), g.val x = (((s g).val : ℤ) : Ω) * x := by
  by_cases ht : ∀ g, s g = 1
  · exact ⟨1,one_ne_zero,fun g => by simp [ht]⟩
  push Not at ht
  obtain ⟨g,hg⟩ := ht
  let d := D (base v)
  let : CompactSpace d := decomposition_compact K (base v).w
  let H := s.ker.map d.subtype
  have hk : IsClosed (s.ker : Set d) :=
    s.ker.isClosed_of_isOpen (IsLocallyConstant.iff_isOpen_fiber.mp hs 1)
  have hH : IsClosed (H : Set Γ) := (hk.isCompact.image continuous_subtype_val).isClosed
  have hng : g.val ∉ H := by
    rintro ⟨b,hb,he⟩
    exact hg ((show b = g from Subtype.ext he) ▸ (show s b = 1 from hb))
  obtain ⟨y,hy,hgy⟩ := separates H hH g.val hng
  have eq (a b : d) (h : s a = s b) : a.val y = b.val y := by
    have hm : a⁻¹ * b ∈ s.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
    have hh := hy (a⁻¹ * b).val ⟨_,hm,rfl⟩
    change a.val.symm (b.val y) = y at hh
    exact (a.val.symm_apply_eq.mp hh).symm
  have hneg : s g = -1 := (Int.units_eq_one_or (s g)).resolve_left hg
  refine ⟨y - g.val y,sub_ne_zero.mpr hgy.symm,?_⟩
  intro b
  rw [map_sub]
  change b.val y - (b * g).val y = _
  rcases Int.units_eq_one_or (s b) with hb|hb
  · have e₁ : b.val y = y := eq b 1 (by rw [hb,map_one])
    have e₂ := eq (b*g) g (by rw [map_mul,hb,one_mul])
    rw [e₁,e₂,hb]; simp
  · have e₁ := eq b g (hb.trans hneg.symm)
    have e₂ : (b*g).val y = y := eq (b*g) 1 (by simp [hb,hneg])
    rw [e₁,e₂,hb]; simp

theorem square_fixed (v : FinPrime K) (s : D (base v) →* ℤˣ)
    {x : Ω} (hx : ∀ g : D (base v), g.val x = (((s g).val : ℤ) : Ω) * x)
    (g : D (base v)) : g.val (x^2) = x^2 := by
  rw [map_pow,hx]
  rcases Int.units_eq_one_or (s g) with h|h <;> simp [h]

#print axioms eigenvector
#print axioms square_fixed
end GlobalProof.FF.Quad
end
