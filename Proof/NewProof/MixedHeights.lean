module

public import NewProof.MixedIntegral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transport from the initial marks, and from the input of the mixed
step to its temporary lift, always comparing different actual quotient rings. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix
variable {R ι G D E U : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group G]
variable [Group D] [Group E] [Group U] {I : Ideal R} {π : R} {m n a w h : ℕ}
variable {ρ : G →* GL ι (R ⧸ I)} {δ : G →* D} {ε : G →* E} {η : G →* U}
variable {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}
variable {P₀ : G →* GL ι (trunc I h)}

/-- Equality at any shared depth, without a chosen lift of all matrix entries. -/
def Agree (ham : a ≤ m) (han : a ≤ n) (A : G →* GL ι (trunc I m))
    (C : G →* GL ι (trunc I n)) : Prop :=
  ∀ g, GeneralLinearGroup.map (red I ham) (A g) = GeneralLinearGroup.map (red I han) (C g)

theorem red_chain (I : Ideal R) (hw : w ≤ a) (ha : a ≤ m) (B : GL ι (trunc I m)) :
    GeneralLinearGroup.map (red I hw) (GeneralLinearGroup.map (red I ha) B) =
      GeneralLinearGroup.map (red I (hw.trans ha)) B := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (B.val i j)
  rw [← hx]; rfl

theorem res_chain (I : Ideal R) (hw : 1 ≤ a) (ha : a ≤ m) (B : GL ι (trunc I m)) :
    GeneralLinearGroup.map (res I hw) (GeneralLinearGroup.map (red I ha) B) =
      GeneralLinearGroup.map (res I (hw.trans ha)) B := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (B.val i j)
  rw [← hx]; rfl

variable {ham : a ≤ m} {han : a ≤ n}

theorem Agree.trans {hah : a ≤ h} (hp : Agree hah ham P₀ A)
    (he : Agree ham han A C) : Agree hah han P₀ C :=
  fun g => (hp g).trans (he g)

theorem Agree.weaken (he : Agree ham han A C) (hw : w ≤ a) :
    Agree (hw.trans ham) (hw.trans han) A C := by
  intro g
  rw [← red_chain I hw ham,← red_chain I hw han,he g]

theorem Agree.residual (he : Agree ham han A C) (ha : 1 ≤ a)
    (hρ : ∀ g, GeneralLinearGroup.map (res I (ha.trans ham)) (A g) = ρ g) :
    ∀ g, GeneralLinearGroup.map (res I (ha.trans han)) (C g) = ρ g := by
  intro g
  rw [← res_chain I ha han,← he g,res_chain,hρ]

theorem Agree.close {C' : G →* GL ι (trunc I n)} (he : Agree ham han A C)
    (hc : Close (gamma (layerIdeal I n) a) C C') : Agree ham han A C' :=
  fun g => (he g).trans (hc.red han g).symm

theorem Agree.width (he : Agree ham han A C) (hw : w ≤ a) (hε : ε.ker ≤ η.ker) :
    WidthKernel (layerIdeal I n) w C ε ≤ WidthKernel (layerIdeal I m) w A η := by
  intro g hg
  refine ⟨?_,hε hg.2⟩
  have hc : C g ∈ principal (layerIdeal I n) w := hg.1
  rw [layer_principal I (hw.trans han),MonoidHom.mem_ker] at hc
  change A g ∈ principal (layerIdeal I m) w
  rw [layer_principal I (hw.trans ham),MonoidHom.mem_ker,he.weaken hw g,hc]

theorem width_residual (hw : 1 ≤ w) (hm : 1 ≤ m)
    (hρ : ∀ g, GeneralLinearGroup.map (res I hm) (A g) = ρ g) :
    WidthKernel (layerIdeal I m) w A η ≤ ρ.ker := by
  intro g hg
  have ha : A g ∈ principal (layerIdeal I m) 1 := principal_anti hw hg.1
  rw [principal_eq_ker (layer_kernel I hm),MonoidHom.mem_ker,hρ] at ha
  exact ha

/-- External coordinates are fixed first. A change in the joint kernel
gives the required matrix, and the resulting source element lies in the
field kernel defined with only the width and the small cyclotomic quotient. -/
theorem prescribe (hw : 1 ≤ w) (hm : 1 ≤ m) (d : D →* (trunc I m)ˣ)
    (hρ : ∀ g, GeneralLinearGroup.map (res I hm) (A g) = ρ g)
    (hδ : ∀ g, GeneralLinearGroup.det (A g) = d (δ g))
    (hfull : (joint ρ δ ε).map A = gamma (layerIdeal I m) 1)
    (hε : ε.ker ≤ η.ker) {α : G} (hα : ρ α = 1) (hd : δ α = 1) (hη : η α = 1)
    {T : GL ι (trunc I m)} (ht : T ∈ gamma (layerIdeal I m) w) :
    ∃ g ∈ WidthKernel (layerIdeal I m) w A η, A g = T ∧ ρ g = 1 ∧ δ g = 1 ∧ ε g = ε α := by
  have hα' : A α ∈ gamma (layerIdeal I m) 1 := by
    rw [layer_gamma I hm]
    refine ⟨(hρ α).trans hα,?_⟩
    change GeneralLinearGroup.det (A α) = 1
    rw [hδ,hd,map_one]
  have hT := (gamma (layerIdeal I m) 1).mul_mem
    ((gamma (layerIdeal I m) 1).inv_mem hα') (gamma_anti hw ht)
  rw [← hfull] at hT
  obtain ⟨x,hx,he⟩ := hT
  have hA : A (α*x) = T := by rw [map_mul,he,mul_inv_cancel_left]
  have hηx : η x = 1 := hε hx.2
  have hrx : ρ x = 1 := hx.1.1
  have hdx : δ x = 1 := hx.1.2
  have hex : ε x = 1 := hx.2
  refine ⟨α*x,⟨?_,?_⟩,hA,?_,?_,?_⟩
  · change A (α*x) ∈ principal (layerIdeal I m) w
    rw [hA]; exact gamma_principal ht
  · change η (α*x) = 1
    rw [map_mul,hη,hηx,mul_one]
  · rw [map_mul,hα,hrx,mul_one]
  · rw [map_mul,hd,hdx,mul_one]
  · rw [map_mul,hex,mul_one]

variable {p : ℕ} [NeZero p] [Module (ZMod p) (R ⧸ I)] {δ₀ : G →* Rˣ}

/-- Initial marks only, independent of the current representation. -/
structure Marks (p : ℕ) [NeZero p] [Module (ZMod p) (R ⧸ I)] (π : R) (hh : 2 ≤ h)
    (P₀ : G →* GL ι (trunc I h)) (δ₀ : G →* Rˣ) (ε : G →* E) where
  roots : Set (Matrix ι ι (R ⧸ I))
  span : ∀ Z : Matrix ι ι (R ⧸ I), Z.trace = 0 → Z ∈ Submodule.span (ZMod p) roots
  nilpotent : ∀ Z ∈ roots, ∃ (τ : G) (X : Matrix ι ι R),
    (Ideal.Quotient.mk I).mapMatrix X = Z ∧ δ₀ τ = 1 ∧ ε τ = 1 ∧ AtMark hh hh P₀ P₀ τ (π • X)
  diagonal : ∀ i : ι, ∃ τ : G, ε τ = 1 ∧ AtMark hh hh P₀ P₀ τ (single i i π)

variable {hh : 2 ≤ h} {hm : 2 ≤ m}

omit [NeZero p] [Module (ZMod p) (R ⧸ I)] in
theorem at_mark_here {τ : G} {Y : Matrix ι ι R} (he : Agree hh hm P₀ A)
    (ht : AtMark hh hh P₀ P₀ τ Y) : AtMark hm hh A P₀ τ Y :=
  ⟨(he τ).symm,ht.2⟩

theorem Marks.full (M : Marks p π hh P₀ δ₀ ε) (i₀ : ι) (hI : I = Ideal.span {π})
    (he : Agree hh hm P₀ A)
    (hρ : ∀ g, GeneralLinearGroup.map (res I ((show 1 ≤ 2 by decide).trans hm)) (A g) = ρ g)
    (hδ : ∀ g, GeneralLinearGroup.det (A g) = Units.map (proj I m).toMonoidHom (δ₀ g)) :
    (joint ρ δ₀ ε).map A = gamma (layerIdeal I m) 1 ∧
      DiagonalInertia (layerIdeal I m) (proj I m π) A ε := by
  constructor
  · rw [layer_gamma I (by omega)]
    apply marked_heights (P₀:=P₀) i₀ hm hh hI hρ hδ M.span
    · rintro x hx Z hZ
      obtain rfl : x = π := hx
      obtain ⟨τ,Y,hY,hδτ,hετ,ht⟩ := M.nilpotent Z hZ
      exact ⟨τ,Y,hY,hδτ,hετ,at_mark_here he ht⟩
    · intro x hx i
      obtain rfl : x = π := hx
      obtain ⟨τ,_,ht⟩ := M.diagonal i
      exact ⟨τ,at_mark_here he ht⟩
  · intro i
    obtain ⟨τ,hετ,ht⟩ := M.diagonal i
    have hi : π ∈ I := hI.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have hd : Deep I 1 (single i i π) := Deep.single i i (by rw [pow_one]; exact hi)
    have ht' := (at_mark_here he ht).term hd
    rw [RingHom.mapMatrix_apply,Matrix.map_single] at ht'
    exact ⟨τ,hετ,ht'⟩

end NewProof.Mixed
