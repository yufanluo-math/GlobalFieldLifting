module

public import NewProof.GradedQuotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The marked-prime lemma in two quotient rings of possibly different heights.
The inertia generators need no choice of compatible conjugating matrices at
the two heights. Only their common reduction at height two is used. -/
noncomputable section
namespace NewProof.Graded
open Matrix
variable {R ι G E : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {S : Set R} {m h : ℕ} [Group G] [Group E]

/-- Value prescribed at a mark in the original lift, together with agreement
of the later lift modulo the square of the ideal. -/
def AtMark (hm : 2 ≤ m) (hh : 2 ≤ h) (P : G →* GL ι (trunc I m))
    (P₀ : G →* GL ι (trunc I h)) (τ : G) (X : Matrix ι ι R) : Prop :=
  GeneralLinearGroup.map (red I hm) (P τ) = GeneralLinearGroup.map (red I hh) (P₀ τ) ∧
  ∃ C D : GL ι (trunc I h),
    GeneralLinearGroup.map (res I (by omega)) C = 1 ∧
    D.val = 1+(proj I h).mapMatrix X ∧ P₀ τ = C*D*C⁻¹

variable {P : G →* GL ι (trunc I m)} {P₀ : G →* GL ι (trunc I h)}
variable {ρ : G →* GL ι (R ⧸ I)} {δ : G →* Rˣ} {ε : G →* E}

theorem AtMark.term {hm : 2 ≤ m} {hh : 2 ≤ h} {τ : G} {X : Matrix ι ι R}
    (h : AtMark hm hh P P₀ τ X) (hx : Deep I 1 X) :
    Deep (layerIdeal I m) 2 ((P τ).val-1-(proj I m).mapMatrix X) := by
  obtain ⟨he,C,D,hc,hd,hb⟩ := h
  exact layer_mark hm hh he hx hc hd hb

variable {p : ℕ} [NeZero p] [Module (ZMod p) (R ⧸ I)] {N : Set (Matrix ι ι (R ⧸ I))}

/-- Applies to O/(π^m) by S = {π}, and also to several generators. The
two full characters occur in the kernel, even when reduction of the determinant
at height m alone loses information. -/
theorem marked_heights (i₀ : ι) (hm : 2 ≤ m) (hh : 2 ≤ h) (hgen : I = Ideal.span S)
    (hρ : ∀ g, GeneralLinearGroup.map (res I (by omega)) (P g) = ρ g)
    (hδ : ∀ g, GeneralLinearGroup.det (P g) = Units.map (proj I m).toMonoidHom (δ g))
    (hspan : ∀ Z : Matrix ι ι (R ⧸ I), Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ x ∈ S, ∀ Z ∈ N, ∃ (τ : G) (X : Matrix ι ι R),
      (Ideal.Quotient.mk I).mapMatrix X = Z ∧ δ τ = 1 ∧ ε τ = 1 ∧ AtMark hm hh P P₀ τ (x • X))
    (hdiag : ∀ x ∈ S, ∀ i : ι, ∃ τ : G, AtMark hm hh P P₀ τ (single i i x)) :
    (joint ρ δ ε).map P =
      (GeneralLinearGroup.map (n:=ι) (res I (m:=m) (by omega))).ker ⊓
        GeneralLinearGroup.det.ker := by
  have h₁ : 1 ≤ m := by omega
  have hS : S ⊆ I := by rw [hgen]; exact Ideal.subset_span
  have hg : layerIdeal I m = Ideal.span (proj I m '' S) := by
    unfold layerIdeal
    exact (congrArg (Ideal.map (proj I m)) hgen).trans (Ideal.map_span _ _)
  have hs : (proj I m '' S) ⊆ layerIdeal I m := by
    rw [hg]; exact Ideal.subset_span
  rw [← layer_gamma I h₁]
  apply marked_kernel i₀ (layer_kernel I h₁) hs (hg.le.trans le_sup_left)
    (layer_nilpotent I m) hρ hδ hspan
  · rintro _ ⟨x,hx,rfl⟩ Z hz
    obtain ⟨τ,X,hX,hτ,hε,ha⟩ := hN _ hx _ hz
    have hd := Deep.scalar (hS hx) X
    have he := ha.term hd
    have hr := principal_of_mark hd he h₁
    rw [proj_smul] at he
    exact ⟨τ,(proj I m).mapMatrix X,hX,(hρ τ).symm.trans hr,hτ,hε,he⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    obtain ⟨τ,ha⟩ := hdiag _ hx i
    have hd : Deep I 1 (single i i x) := Deep.single _ _ (by rw [pow_one]; exact hS hx)
    have he := ha.term hd
    have hr := principal_of_mark hd he h₁
    rw [RingHom.mapMatrix_apply,Matrix.map_single] at he
    exact ⟨τ,(hρ τ).symm.trans hr,he⟩

end NewProof.Graded
