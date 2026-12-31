module

public import NewProof.GradedMarks

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The full congruence image in the joint kernel. The source group is arbitrary
and the full determinant and auxiliary character are retained separately. -/

noncomputable section
namespace NewProof.Graded
open Matrix
open scoped commutatorElement
variable {R k ι G Δ E : Type*} [CommRing R] [CommRing k] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {q : R →+* k} {S : Set R} {N : Set (Matrix ι ι k)}

theorem principal_eq_ker (hq : RingHom.ker q = I) :
    principal (ι:=ι) I 1 = (GeneralLinearGroup.map (n:=ι) q).ker := by
  apply SetLike.ext
  intro A
  rw [mem_principal]
  change Deep I 1 (A.val-1) ↔ GeneralLinearGroup.map q A = 1
  have he : Deep I 1 (A.val-1) ↔ q.mapMatrix (A.val-1) = 0 := by
    constructor
    · intro h
      apply Matrix.ext
      intro i j
      have h' := h i j
      rw [pow_one,← hq] at h'
      exact h'
    · intro h i j
      rw [pow_one,← hq]
      exact congrArg (fun X : Matrix ι ι k => X i j) h
  rw [he, map_sub, map_one, sub_eq_zero]
  exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Deep.scalar {x : R} (hx : x ∈ I) (X : Matrix ι ι R) : Deep I 1 (x • X) := by
  intro i j
  rw [pow_one]
  exact I.mul_mem_right _ hx

theorem conjugation_first {A C : GL ι R} (ha : A ∈ principal I 1)
    (hc : C ∈ principal I 1) : Deep I 2 ((C*A*C⁻¹).val-A.val) := by
  have h := comm_deep (mem_principal.mp hc) (mem_principal.mp ha)
  rw [show 1+1 = 2 by decide] at h
  have ht := h.mul_right A.val
  rw [sub_mul, one_mul, ← Units.val_mul, commutatorElement_def, inv_mul_cancel_right] at ht
  exact ht

variable [Group G] [Group Δ] [Group E]
variable {P : G →* GL ι R} {ρ : G →* GL ι k} {δ : G →* Δ} {ε : G →* E} {red : Δ →* Rˣ}

def joint (ρ : G →* GL ι k) (δ : G →* Δ) (ε : G →* E) : Subgroup G :=
  ρ.ker ⊓ δ.ker ⊓ ε.ker

instance joint_normal (ρ : G →* GL ι k) (δ : G →* Δ) (ε : G →* E) :
    (joint ρ δ ε).Normal := by unfold joint; infer_instance

theorem map_joint_le (hq : RingHom.ker q = I)
    (hρ : ∀ g, GeneralLinearGroup.map q (P g) = ρ g)
    (hδ : ∀ g, GeneralLinearGroup.det (P g) = red (δ g)) :
    (joint ρ δ ε).map P ≤ gamma I 1 := by
  rintro _ ⟨g,⟨⟨h₁,h₂⟩,_⟩,rfl⟩
  constructor
  · rw [principal_eq_ker hq]
    exact (hρ g).trans h₁
  · exact (hδ g).trans ((congrArg red (show δ g = 1 from h₂)).trans (map_one _))

theorem map_normal_comm_le (K L : Subgroup G) [L.Normal] (P : G →* GL ι R) :
    ⁅K.map P,L.map P⁆ ≤ L.map P := by
  rw [← Subgroup.map_commutator]
  exact Subgroup.map_mono (Subgroup.commutator_le_right _ _)

variable {p : ℕ} [NeZero p] [Module (ZMod p) k]

theorem marked_kernel (i₀ : ι) (hq : RingHom.ker q = I) (hS : S ⊆ I)
    (hgen : I ≤ Ideal.span S ⊔ I^2) (hnil : IsNilpotent I)
    (hρ : ∀ g, GeneralLinearGroup.map q (P g) = ρ g)
    (hδ : ∀ g, GeneralLinearGroup.det (P g) = red (δ g))
    (hspan : ∀ Z : Matrix ι ι k, Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ x ∈ S, ∀ Z ∈ N, ∃ (τ : G) (X : Matrix ι ι R),
      q.mapMatrix X = Z ∧ ρ τ = 1 ∧ δ τ = 1 ∧ ε τ = 1 ∧
      Deep I 2 ((P τ).val-1-x • X))
    (hdiag : ∀ x ∈ S, ∀ i : ι, ∃ τ : G, ρ τ = 1 ∧
      Deep I 2 ((P τ).val-1-single i i x)) :
    (joint ρ δ ε).map P = gamma I 1 := by
  let C := (joint ρ δ ε).map P
  let B := ρ.ker.map P
  have hc : C ≤ gamma I 1 := map_joint_le hq hρ hδ
  have hcb : C ≤ B := Subgroup.map_mono (inf_le_left.trans inf_le_left)
  have hmc : ∀ x ∈ S, N ⊆ marked I C q x := by
    intro x hx Z hz
    obtain ⟨τ,X,hxq,h₁,h₂,h₃,he⟩ := hN _ hx _ hz
    exact ⟨X,hxq,Deep.scalar (hS hx) X,P τ,⟨τ,⟨⟨h₁,h₂⟩,h₃⟩,rfl⟩,he⟩
  have hdc : Covers I 1 C := marked_covers i₀ hq.le hS hgen hspan hmc
  have hdb : Diagonals I 1 B := by
    apply marked_diagonals hgen
    intro x hx i
    obtain ⟨τ,h₁,he⟩ := hdiag _ hx i
    exact ⟨Deep.single i i (by rw [pow_one]; exact hS hx),P τ,⟨τ,h₁,rfl⟩,he⟩
  exact gamma_eq_of_nilpotent hnil le_rfl hc (iterate_layers i₀ (hdc.mono hcb) hdb hdc
    (map_normal_comm_le ρ.ker (joint ρ δ ε) P))

/-- The correction is the image of an actual commutator product in the source,
and all abelian coordinates vanish on that same product. -/
theorem lift_commutator {A : GL ι R} (K : Subgroup G)
    (h : ⁅K.map P,K.map P⁆ = gamma I 2) (ha : A ∈ gamma I 2) :
    ∃ g ∈ ⁅K,K⁆, P g = A ∧
      ∀ {T : Type*} [CommGroup T] (χ : G →* T), χ g = 1 := by
  rw [← h,← Subgroup.map_commutator] at ha
  obtain ⟨g,hg,rfl⟩ := ha
  refine ⟨g,hg,rfl,?_⟩
  intro T _ χ
  have hle : ⁅K,K⁆ ≤ χ.ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    change χ ⁅a,b⁆ = 1
    simp [commutatorElement_def, mul_assoc]
  exact hle hg

end NewProof.Graded
