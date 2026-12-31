module

public import NewProof.MixedLocal
public import NewProof.MixedHeights

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Old and temporary inputs to the mixed step. A temporary Frobenius is only
specified at height a. No integral local lift of its current value is used. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix IsDiscreteValuationRing
variable {G P B D R ι : Type} [Group G] [TopologicalSpace G] [CommGroup D]
variable [CommRing R] [Fintype ι] [DecidableEq ι]
variable {X : Sites G P B} {b : B} {I : Ideal R} {i j : ι} {hij : i ≠ j}
variable {n a m w L : ℕ} {A C : G →* GL ι (trunc I n)} {δ : G →* Rˣ}

/-- Congruence with a fixed integral old local target, up to a conjugation
in the determinant-one kernel at the upper finite height. -/
def OldTarget (X : Sites G P B) (b : B) (A : G →* GL ι (trunc I n)) (δ : G →* Rˣ)
    (a : ℕ) (σ : X.decomp b →* GL ι R) : Prop :=
  (∀ g, GeneralLinearGroup.det (σ g) = δ g) ∧
  (∀ h : ℕ, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I h) (σ g))) ∧
  ∃ k ∈ gamma (ι:=ι) (layerIdeal I n) a, ∀ g : X.decomp b,
    A g = k * GeneralLinearGroup.map (proj I n) (σ g) * k⁻¹

theorem OldTarget.update {σ : X.decomp b →* GL ι R} (h : OldTarget X b A δ a σ)
    (hc : X.ConjugateAt (gamma (layerIdeal I n) a) A C b) : OldTarget X b C δ a σ := by
  obtain ⟨hd,hl,k,hk,he⟩ := h
  obtain ⟨u,hu,hc⟩ := hc
  refine ⟨hd,hl,u*k,(gamma _ _).mul_mem hu hk,?_⟩
  intro g
  rw [hc g g.property,he,_root_.mul_inv_rev]
  simp only [mul_assoc]

theorem OldTarget.lift [IsLocalRing R] {σ : X.decomp b →* GL ι R}
    (h : OldTarget X b A δ a σ) (i₀ : ι) (hI : I ≠ ⊤) (hn : 1 ≤ n) (ha : a ≤ n) :
    ∃ U ∈ gamma (ι:=ι) I a, ∃ σ' : X.decomp b →* GL ι R,
      LocalLift (X.decomp b) A δ σ' ∧ ∀ g, σ' g = U * σ g * U⁻¹ := by
  obtain ⟨hd,hl,k,hk,he⟩ := h
  obtain ⟨U,hu,hU,_⟩ := lift_gamma i₀ hI hn ha hk
  let σ' := (MulAut.conj U).toMonoidHom.comp σ
  have h' (g) : σ' g = U * σ g * U⁻¹ := rfl
  refine ⟨U,hu,σ',⟨?_,?_⟩,h'⟩
  · intro g
    rw [h',map_mul,map_mul,map_inv,hU,he,map_mul,map_mul,map_inv,hd]
    simp [mul_comm,mul_assoc]
  · intro h
    let V := GeneralLinearGroup.map (proj I h) U
    have he' : (fun g => GeneralLinearGroup.map (proj I h) (σ' g)) =
        (fun T => V*T*V⁻¹) ∘ (fun g => GeneralLinearGroup.map (proj I h) (σ g)) := by
      funext g
      rw [h',map_mul,map_mul,map_inv]; rfl
    rw [he']
    exact (hl h).comp _

variable {δ₀ : G →* D} {ε : G →* (trunc I L)ˣ}
variable {π Q : R} {F : SpecialLinearGroup ι R} {han : a ≤ n}

/-- The two signs include the paired inertias. The local Frobenius at
the temporary place has no prescribed higher coefficients. -/
def TemporaryAt (X : Sites G P B) (b : B) (han : a ≤ n) (A : G →* GL ι (trunc I n))
    (δ₀ : G →* D) (ε : G →* (trunc I L)ˣ) (hij : i ≠ j) (π Q : R)
    (w : ℕ) (F : SpecialLinearGroup ι R) : Prop :=
  δ₀ (X.φ b) = 1 ∧ (ε (X.φ b)).val = proj I L Q ∧
    ∃ (U : GL ι R) (l : ℕ) (y : R), l < w ∧ (y = π^(a+l) ∨ y = -(π^(a+l))) ∧
      A (X.τ b) = GeneralLinearGroup.map (proj I n)
        (frame U (SpecialLinearGroup.transvection hij y)) ∧
      GeneralLinearGroup.map (red I han) (A (X.φ b)) =
        GeneralLinearGroup.map (proj I a) (frame U F)

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [TopologicalSpace G] in
theorem TemporaryAt.input (h : TemporaryAt X b han A δ₀ ε hij π Q w F)
    (hI : I = Ideal.span {π}) (hπ : Irreducible π) (ham : a+w = m+1)
    (d : D →* Rˣ) (hd : ∀ g, GeneralLinearGroup.det (A g) =
      Units.map (proj I n).toMonoidHom (d (δ₀ g))) :
    Temporary X (layerIdeal I n) a (δ₀.prod ε)
      (NormGoal I a m n L hij Q F) b (A (X.τ b)) (A (X.φ b)) := by
  obtain ⟨hδ,hε,U,l,y,hl,hy,hτ,hφ⟩ := h
  have hv : addVal R y = ↑(a+l) := by
    rcases hy with rfl|rfl
    · exact hπ.addVal_pow _
    · rw [(addVal R).map_neg,hπ.addVal_pow]
  have ha : (a:ℕ∞) ≤ addVal R y := by rw [hv]; exact_mod_cast (Nat.le_add_right a l)
  have hm : addVal R y ≤ m := by rw [hv]; exact_mod_cast (show a+l ≤ m by omega)
  have hi : y ∈ I^a := by rw [hI,valuation_mem hπ]; exact ha
  refine ⟨?_,GeneralLinearGroup.map (proj I n) (frame U F),⟨hδ,hε,U,y,ha,hm,hτ,rfl⟩,?_,?_⟩
  · rw [hτ]
    exact map_gamma (transvection_gamma U hij hi) n
  · rw [hd,hδ,map_one,map_one,GeneralLinearGroup.map_det,frame_det,map_one]
  · rw [layer_difference han,layer_gl,hφ]

end NewProof.Mixed
