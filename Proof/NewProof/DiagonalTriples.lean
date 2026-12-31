module

public import NewProof.DiagonalCup
public import NewProof.GradedHeights

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The actual range of three homomorphisms

The marked image theorem at two heights supplies the special subgroup.
The full determinant is used unrestrictedly in the second coordinate.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded IsLocalRing PowerSeries

variable {n G O E : Type*} [Fintype n] [DecidableEq n] [Group G] [CommGroup E]
    [CommRing O] {I : Ideal O} {m h : ℕ}

abbrev triples (P : G →* GL n (trunc I m)) (δ : G →* Oˣ) (ε : G →* E) :=
  (P.prod (δ.prod ε)).range

abbrev matrixPart (P : G →* GL n (trunc I m)) (δ : G →* Oˣ) (ε : G →* E) :=
  (MonoidHom.fst _ _).comp (triples P δ ε).subtype

abbrev extraPart (P : G →* GL n (trunc I m)) (δ : G →* Oˣ) (ε : G →* E) :=
  (MonoidHom.snd _ _).comp (triples P δ ε).subtype

abbrev cycloPart {p : ℕ} (P : G →* GL n (trunc I m)) (δ : G →* Oˣ) (ε : G →* E)
    (ν : E →* (ZMod p)ˣ) :=
  ν.comp ((MonoidHom.snd _ _).comp (extraPart P δ ε))

variable {P : G →* GL n (trunc I m)} {δ : G →* Oˣ} {ε : G →* E}

theorem cyclo_trivial {p : ℕ} (ν : E →* (ZMod p)ˣ) (ζ : Oˣ) (g : triples P δ ε)
    (hg : extraPart P δ ε g ∈ Subgroup.zpowers (ζ, (1 : E))) : cycloPart P δ ε ν g = 1 := by
  obtain ⟨d,hd⟩ := Subgroup.mem_zpowers_iff.mp hg
  change ν ((extraPart P δ ε g).2) = 1
  rw [← hd]
  simp

theorem layer_uniformizer {π : O} (hi : I = Ideal.span {π}) (m : ℕ) :
    layerIdeal I m = Ideal.span {proj I m π} := by
  subst I
  rw [layer_span,Set.image_singleton]

theorem triple_image {π : O} (hi : I = Ideal.span {π}) {ρ : G →* GL n (O ⧸ I)}
    (hd : ∀ g, GeneralLinearGroup.det (P g) = Units.map (proj I m).toMonoidHom (δ g))
    (hs : (joint ρ δ ε).map P = gamma (layerIdeal I m) 1) :
    JointImage (matrixPart P δ ε) (extraPart P δ ε) (proj I m π) where
  separate := fun _ _ h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)
  det_one := by
    rintro ⟨_,g,rfl⟩ he
    change GeneralLinearGroup.det (P g) = 1
    rw [hd, show δ g = 1 from congrArg Prod.fst he, map_one]
  special := by
    intro A hA
    rw [principalSL,← layer_uniformizer hi,← hs] at hA
    obtain ⟨g,⟨⟨_,h₁⟩,h₂⟩,hg⟩ := hA
    exact ⟨(P.prod (δ.prod ε)).rangeRestrict g, hg, Prod.ext h₁ h₂⟩

variable {p : ℕ} [NeZero p] [Module (ZMod p) (O ⧸ I)]
    {P₀ : G →* GL n (trunc I h)} {ρ : G →* GL n (O ⧸ I)} {N : Set (Matrix n n (O ⧸ I))}

theorem triple_marked (i₀ : n) {π : O} (hi : I = Ideal.span {π})
    (hm : 2 ≤ m) (hh : 2 ≤ h)
    (hρ : ∀ g, GeneralLinearGroup.map (res I (by omega)) (P g) = ρ g)
    (hd : ∀ g, GeneralLinearGroup.det (P g) = Units.map (proj I m).toMonoidHom (δ g))
    (hspan : ∀ Z : Matrix n n (O ⧸ I), Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ Z ∈ N, ∃ (τ : G) (A : Matrix n n O), (Ideal.Quotient.mk I).mapMatrix A = Z ∧
      δ τ = 1 ∧ ε τ = 1 ∧ AtMark hm hh P P₀ τ (π • A))
    (hdiag : ∀ i, ∃ τ, AtMark hm hh P P₀ τ (single i i π)) :
    JointImage (matrixPart P δ ε) (extraPart P δ ε) (proj I m π) := by
  apply triple_image (ρ := ρ) hi hd
  rw [layer_gamma I (by omega)]
  exact marked_heights i₀ hm hh hi hρ hd hspan
    (fun x hx => (show x = π from hx).symm ▸ hN)
    (fun x hx => (show x = π from hx).symm ▸ hdiag)

theorem quotient_local [IsLocalRing O] (hI : I ≤ maximalIdeal O) (hm : 1 ≤ m) :
    IsLocalRing (trunc I m) := by
  let : Nontrivial (trunc I m) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal O).IsMaximal))
      ((Ideal.pow_le_self (by omega)).trans hI))
  exact IsLocalRing.of_surjective' (proj I m) Ideal.Quotient.mk_surjective

theorem quotient_mem [IsLocalRing (trunc I m)] {π : O} (hi : I = Ideal.span {π}) :
    proj I m π ∈ maximalIdeal (trunc I m) := by
  have hn : IsNilpotent (proj I m π) := by
    refine ⟨m,?_⟩
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hi,Ideal.span_singleton_pow]; exact Ideal.subset_span rfl
  exact (mem_maximalIdeal _).mpr hn.not_isUnit

variable {k : Type*} [Field k] {w : ℕ}

abbrev reduction (hm : w+1 ≤ m) (s : trunc I (w+1) ≃+* Level k (w+1)) :=
  s.toRingHom.comp (red I hm)

theorem reduction_surjective (hm : w+1 ≤ m) (s : trunc I (w+1) ≃+* Level k (w+1)) :
    Function.Surjective (reduction hm s) :=
  s.surjective.comp (Ideal.Quotient.factor_surjective _)

theorem reduction_kernel {π : O} (hi : I = Ideal.span {π})
    (hm : w+1 ≤ m) (s : trunc I (w+1) ≃+* Level k (w+1)) :
    RingHom.ker (reduction hm s) = (Ideal.span {proj I m π})^(w+1) := by
  unfold reduction
  rw [RingHom.ker_comp_of_injective _ (show Function.Injective s.toRingHom from s.injective),
    layer_kernel_pow, layer_uniformizer hi]

#print axioms triple_marked
end NewProof.Diagonal
