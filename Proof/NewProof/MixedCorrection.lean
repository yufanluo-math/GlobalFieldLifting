module

public import NewProof.MixedPower

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The mixed characteristic Frobenius correction is a product of commutators
in the source group. In particular it preserves every abelian coordinate.
It is enough to use the subgroup cutting out the width-w matrix and the
cyclotomic character, without imposing a determinant condition on it. -/
noncomputable section
namespace NewProof.Mixed
open Matrix Graded IsLocalRing
open scoped commutatorElement
variable {G R ι E : Type*} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι] [Group E]
variable {I : Ideal R} {π : R} {p w r a : ℕ} {K : Subgroup G}
variable {P : G →* GL ι R} {ε : G →* E}

/-- Any width-w matrix with determinant one can be realized by a source
element with trivial cyclotomic coordinate, by the first congruence image. -/
def Full (I : Ideal R) (P : G →* GL ι R) (ε : G →* E) : Prop :=
  ∀ A ∈ gamma I 1, ∃ g, P g = A ∧ ε g = 1

/-- The actual diagonal marks in the matrix coordinate before taking powers. -/
def DiagonalInertia (I : Ideal R) (π : R) (P : G →* GL ι R) (ε : G →* E) : Prop :=
  ∀ i : ι, ∃ τ, ε τ = 1 ∧ Deep I 2 ((P τ).val-1-single i i π)

def WidthKernel (I : Ideal R) (w : ℕ) (P : G →* GL ι R) (ε : G →* E) : Subgroup G :=
  (principal I w).comap P ⊓ ε.ker

theorem full_of_joint {k D : Type*} [CommRing k] [Group D]
    {ρ : G →* GL ι k} {δ : G →* D}
    (h : (joint ρ δ ε).map P = gamma I 1) : Full I P ε := by
  intro A ha
  rw [← h] at ha
  obtain ⟨g,hg,he⟩ := ha
  exact ⟨g,he,hg.2⟩

theorem WidthKernel.upper (I : Ideal R) (w : ℕ) (P : G →* GL ι R) (ε : G →* E) :
    (WidthKernel I w P ε).map P ≤ principal I w := by
  rintro _ ⟨g,hg,rfl⟩; exact hg.1

theorem WidthKernel.lower (hw : 1 ≤ w) (h : Full I P ε) :
    gamma I w ≤ (WidthKernel I w P ε).map P := by
  intro A ha
  obtain ⟨g,hg,hε⟩ := h A (gamma_anti hw ha)
  exact ⟨g,⟨show P g ∈ principal I w from hg.symm ▸ gamma_principal ha,hε⟩,hg⟩

theorem width_diagonals (hπ : I = Ideal.span {π}) (hp : p.Prime) (hw : w = p^r)
    (hz : (p:R) ∈ I^(w+1)) (hd : DiagonalInertia I π P ε) :
    Diagonals I w ((WidthKernel I w P ε).map P) := by
  have hm : π ∈ I := hπ.symm ▸ Ideal.subset_span (Set.mem_singleton π)
  refine ⟨{π^w},?_,?_⟩
  · rw [hπ,Ideal.span_singleton_pow]; exact le_sup_left
  · intro i x hx
    obtain rfl : x = π^w := hx
    obtain ⟨τ,hε,hτ⟩ := hd i
    have hpw := marked_power_principal i (P τ) hm hp hw hz hτ
    have hker : τ^w ∈ WidthKernel I w P ε := by
      change P (τ^w) ∈ principal I w ∧ ε (τ^w) = 1
      rw [map_pow,map_pow,hε,one_pow]
      exact ⟨hpw,rfl⟩
    exact ⟨Deep.single i i (Ideal.pow_mem_pow hm w),
      (P τ)^w,⟨τ^w,hker,map_pow P _ _⟩,marked_power i (P τ) hm hp hw hz hτ⟩

theorem abelian_comm {C : Type*} [CommGroup C] (χ : G →* C) {g : G} (hg : g ∈ ⁅K,K⁆) :
    χ g = 1 := by
  have h : ⁅K,K⁆ ≤ χ.ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    change χ ⁅a,b⁆ = 1
    simp [commutatorElement_def,mul_assoc]
  exact h hg

theorem relative_gamma {A T : GL ι R} (hdet : GeneralLinearGroup.det A = GeneralLinearGroup.det T)
    (he : Deep I a (T.val-A.val)) : A⁻¹*T ∈ gamma I a := by
  refine mem_gamma.mpr ⟨?_,?_⟩
  · have h := he.mul_left A⁻¹.val
    rw [mul_sub,show A⁻¹.val*A.val = 1 from A.inv_val] at h
    exact h
  · rw [map_mul,map_inv,hdet,inv_mul_cancel]

variable [IsLocalRing R]

theorem nil_le_maximal (hnil : IsNilpotent I) : I ≤ maximalIdeal R := by
  apply le_maximalIdeal
  intro ht
  obtain ⟨u,hu⟩ := hnil
  rw [ht,← Ideal.one_eq_top,one_pow] at hu
  exact one_ne_zero hu

/-- The degree 2w commutators are obtained in the source group, before
taking the joint matrix and abelian coordinates. -/
theorem width_commutators (i₀ : ι) (hπ : I = Ideal.span {π}) (hp : p.Prime)
    (hw : w = p^r) (hz : (p:R) ∈ I^(w+1)) (hnil : IsNilpotent I)
    (h : Full I P ε) (hd : DiagonalInertia I π P ε) (hk : WidthKernel I w P ε ≤ K) :
    gamma I (w+w) ≤ (⁅K,K⁆).map P := by
  have hpos : 1 ≤ w := hw.symm ▸ pow_pos hp.pos r
  have hi := nil_le_maximal hnil
  have hlow := WidthKernel.lower hpos h
  have hc := (gamma_covers i₀ hi hpos).mono hlow
  have he := comm_nilpotent i₀ hi hnil hpos hpos (WidthKernel.upper I w P ε)
    hc (width_diagonals hπ hp hw hz hd)
  rw [← he,Subgroup.map_commutator]
  have ht : (WidthKernel I w P ε).map P ≤ K.map P := Subgroup.map_mono hk
  exact Subgroup.commutator_mono ht (hlow.trans ht)

/-- Correct a chosen Frobenius at depth a without changing any full abelian
character. This works in particular at precision m+1 with a=m-w+1. -/
theorem correct_frobenius (i₀ : ι) (hπ : I = Ideal.span {π}) (hp : p.Prime)
    (hw : w = p^r) (hz : (p:R) ∈ I^(w+1)) (hnil : IsNilpotent I)
    (h : Full I P ε) (hd : DiagonalInertia I π P ε) (hk : WidthKernel I w P ε ≤ K)
    (ha : w+w ≤ a) {φ : G} {T : GL ι R}
    (hdet : GeneralLinearGroup.det (P φ) = GeneralLinearGroup.det T)
    (he : Deep I a (T.val-(P φ).val)) :
    ∃ Δ ∈ ⁅K,K⁆, P (φ*Δ) = T ∧
      ∀ {C : Type*} [CommGroup C] (χ : G →* C), χ (φ*Δ) = χ φ := by
  have ht := gamma_anti ha (relative_gamma hdet he)
  obtain ⟨Δ,hΔ,hval⟩ := width_commutators i₀ hπ hp hw hz hnil h hd hk ht
  refine ⟨Δ,hΔ,?_,?_⟩
  · rw [map_mul,hval,mul_inv_cancel_left]
  · intro C _ χ
    rw [map_mul,abelian_comm χ hΔ,mul_one]

end NewProof.Mixed
