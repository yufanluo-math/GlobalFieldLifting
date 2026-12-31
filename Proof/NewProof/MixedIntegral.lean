module

public import NewProof.MixedMoving

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integral lifts of correction matrices in the mixed step. A prescribed
diagonal matrix remains diagonal. The lifted conjugacies preserve continuity
at every finite height and the integral determinant. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix IsLocalRing
variable {R ι G P B : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group G]
variable {I : Ideal R} {a n : ℕ}

theorem layer_principal (I : Ideal R) (ha : a ≤ n) :
    principal (ι:=ι) (layerIdeal I n) a = (GeneralLinearGroup.map (red I ha)).ker := by
  apply SetLike.ext
  intro U
  rw [mem_principal,layer_deep ha,map_sub,map_one,sub_eq_zero,MonoidHom.mem_ker]
  exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩

theorem layer_difference (ha : a ≤ n) {A C : GL ι (trunc I n)} :
    Deep (layerIdeal I n) a (A.val-C.val) ↔
    GeneralLinearGroup.map (red I ha) A = GeneralLinearGroup.map (red I ha) C := by
  rw [layer_deep ha,map_sub,sub_eq_zero]
  exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩

theorem layer_gl (I : Ideal R) (ha : a ≤ n) (A : GL ι R) :
    GeneralLinearGroup.map (red I ha) (GeneralLinearGroup.map (proj I n) A) =
      GeneralLinearGroup.map (proj I a) A := rfl

theorem layer_span_one {π : R} (hI : I = Ideal.span {π}) (n : ℕ) :
    layerIdeal I n = Ideal.span {proj I n π} := by
  subst I
  rw [layer_span,Set.image_singleton]

theorem Close.red {A C : G →* GL ι (trunc I n)}
    (hc : Close (gamma (layerIdeal I n) a) A C) (ha : a ≤ n) (g : G) :
    GeneralLinearGroup.map (Graded.red I ha) (C g) =
      GeneralLinearGroup.map (Graded.red I ha) (A g) :=
  (layer_difference ha).mp (hc.difference g)

theorem gamma_normal (I : Ideal R) (a : ℕ) : (gamma (ι:=ι) I a).Normal := by
  unfold gamma principal
  infer_instance

theorem gamma_conj (U : GL ι R) {A : GL ι R} (h : A ∈ gamma I a) :
    U*A*U⁻¹ ∈ gamma I a := (gamma_normal I a).conj_mem A h U

variable [IsLocalRing R]

theorem local_trunc (hI : I ≠ ⊤) (hn : 1 ≤ n) : IsLocalRing (trunc I n) := by
  have hne : I^n ≠ ⊤ := fun e => hI (top_unique (e ▸ Ideal.pow_le_self (by omega)))
  let : Nontrivial (trunc I n) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (proj I n) Ideal.Quotient.mk_surjective

/-- A determinant-one congruence matrix lifts integrally at the same
depth. Zeros are preserved entry by entry, including all off-diagonal
zeros of a diagonal correction. -/
theorem lift_gamma (i₀ : ι) (hI : I ≠ ⊤) (hn : 1 ≤ n) (ha : a ≤ n)
    {k : GL ι (trunc I n)} (hk : k ∈ gamma (layerIdeal I n) a) :
    ∃ U ∈ gamma (ι:=ι) I a, GeneralLinearGroup.map (proj I n) U = k ∧
      ∀ i j, k.val i j = 0 → U.val i j = 0 := by
  classical
  have h : ∀ i j, ∃ x : R, proj I n x = k.val i j ∧ (k.val i j = 0 → x = 0) := by
    intro i j
    by_cases he : k.val i j = 0
    · exact ⟨0,(map_zero _).trans he.symm,fun _ => rfl⟩
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (k.val i j)
    exact ⟨x,hx,fun h' => (he h').elim⟩
  choose x hx using h
  let Y := Matrix.of x
  have hy : (proj I n).mapMatrix Y = k.val := Matrix.ext fun i j => (hx i j).1
  have hd : Y.det - 1 ∈ I^n := by
    apply Ideal.Quotient.eq.mp
    change proj I n Y.det = proj I n 1
    rw [RingHom.map_det,hy,map_one]
    exact congrArg Units.val (mem_gamma.mp hk).2
  have hi : I^n ≤ maximalIdeal R :=
    (Ideal.pow_le_self (by omega)).trans (le_maximalIdeal hI)
  obtain ⟨U,hu,he,hz⟩ := correct_one_row_zeros i₀ hi hd
  have hU : GeneralLinearGroup.map (proj I n) U = k := by
    apply Units.ext
    exact Matrix.ext fun i j => (Ideal.Quotient.eq.mpr (show U.val i j - Y i j ∈ I^n
      from he i j)).trans (hx i j).1
  refine ⟨U,⟨?_,hu⟩,hU,fun i j h' => hz i j ((hx i j).2 h')⟩
  have hpr := gamma_principal hk
  rw [layer_principal I ha,MonoidHom.mem_ker,← hU,layer_gl] at hpr
  exact hpr

variable [TopologicalSpace G] {X : Sites G P B} {δ : G →* Rˣ}
variable {A C : G →* GL ι (trunc I n)} {H : Subgroup G}

/-- Adic continuity is recorded as local constancy at every finite height. -/
def LocalLift (H : Subgroup G) (A : G →* GL ι (trunc I n)) (δ : G →* Rˣ)
    (σ : H →* GL ι R) : Prop :=
  (∀ g : H, GeneralLinearGroup.map (proj I n) (σ g) = A g ∧
    GeneralLinearGroup.det (σ g) = δ g) ∧
  ∀ h : ℕ, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I h) (σ g))

theorem lift_conjugacy (i₀ : ι) (hI : I ≠ ⊤) (hn : 1 ≤ n) (ha : a ≤ n)
    {b : B} {σ : X.decomp b →* GL ι R} (hσ : LocalLift (X.decomp b) A δ σ)
    (hc : X.ConjugateAt (gamma (layerIdeal I n) a) A C b) :
    ∃ U ∈ gamma (ι:=ι) I a, ∃ σ' : X.decomp b →* GL ι R,
      LocalLift (X.decomp b) C δ σ' ∧ ∀ g, σ' g = U * σ g * U⁻¹ := by
  obtain ⟨k,hk,he⟩ := hc
  obtain ⟨U,hu,hU,_⟩ := lift_gamma i₀ hI hn ha hk
  let σ' := (MulAut.conj U).toMonoidHom.comp σ
  have h' (g) : σ' g = U * σ g * U⁻¹ := rfl
  refine ⟨U,hu,σ',⟨?_,?_⟩,h'⟩
  · intro g
    rw [h',map_mul,map_mul,map_inv,hU,(hσ.1 g).1,he g g.property,
      map_mul,map_mul,map_inv,(hσ.1 g).2]
    simp [mul_comm, mul_assoc]
  · intro h
    let V := GeneralLinearGroup.map (proj I h) U
    have he' : (fun g => GeneralLinearGroup.map (proj I h) (σ' g)) =
        (fun T => V*T*V⁻¹) ∘ (fun g => GeneralLinearGroup.map (proj I h) (σ g)) := by
      funext g
      rw [h',map_mul,map_mul,map_inv]; rfl
    rw [he']
    exact (hσ.2 h).comp _

end NewProof.Mixed
