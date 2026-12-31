module

public import NewProof.MixedCorrection
public import NewProof.MixedRemoval

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Congruence image and source subgroup throughout a sequence of moves.
In particular the initial full congruence image is needed only once. -/
noncomputable section
namespace NewProof.Mixed
open Matrix Graded
open scoped commutatorElement
variable {G E ι R : Type} [Group G] [Group E] [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {π : R} {w a : ℕ} {P₀ P : G →* GL ι R} {ε : G →* E}

theorem Close.difference (hc : Close (gamma I a) P₀ P) (g : G) :
    Deep I a ((P g).val-(P₀ g).val) := by
  have h := ((mem_gamma.mp (hc g)).1).mul_right (P₀ g).val
  rw [sub_mul,one_mul,← Units.val_mul,inv_mul_cancel_right] at h
  exact h

theorem Close.determinant (hc : Close (gamma I a) P₀ P) (g : G) :
    GeneralLinearGroup.det (P g) = GeneralLinearGroup.det (P₀ g) := by
  have h := (mem_gamma.mp (hc g)).2
  rwa [map_mul,map_inv,mul_inv_eq_one] at h

theorem Close.width (hc : Close (gamma I a) P₀ P) (hw : w ≤ a) :
    WidthKernel I w P ε ≤ WidthKernel I w P₀ ε := by
  intro g hg
  refine ⟨mem_principal.mpr ?_,hg.2⟩
  have h := (mem_principal.mp (show P g ∈ principal I w from hg.1)).sub
    ((hc.difference g).weaken hw)
  rwa [sub_sub_sub_cancel_left] at h

theorem Close.term (hc : Close (gamma I a) P₀ P) (ha : 2 ≤ a) (g : G)
    {X : Matrix ι ι R} (he : Deep I 2 ((P₀ g).val-1-X)) :
    Deep I 2 ((P g).val-1-X) := by
  rw [show (P g).val-1-X = ((P g).val-(P₀ g).val)+((P₀ g).val-1-X) by abel]
  exact ((hc.difference g).weaken ha).add he

theorem Close.diagonal (hc : Close (gamma I a) P₀ P) (ha : 2 ≤ a)
    (hd : DiagonalInertia I π P₀ ε) : DiagonalInertia I π P ε := by
  intro i
  obtain ⟨τ,hε,he⟩ := hd i
  exact ⟨τ,hε,hc.term ha τ he⟩

theorem Close.covers (hc : Close (gamma I a) P₀ P) (ha : 2 ≤ a) (D : Subgroup G)
    (h : Covers I 1 (D.map P₀)) : Covers I 1 (D.map P) := by
  intro X hx ht
  obtain ⟨hX,_,⟨g,hg,rfl⟩,he⟩ := h X hx ht
  exact ⟨hX,P g,⟨g,hg,rfl⟩,hc.term ha g he⟩

theorem diagonal_marks (hπ : I = Ideal.span {π}) (hd : DiagonalInertia I π P ε) :
    Diagonals I 1 ((⊤ : Subgroup G).map P) := by
  have hm : π ∈ I := hπ.symm ▸ Ideal.subset_span (Set.mem_singleton π)
  apply marked_diagonals (S:={π}) (hπ.le.trans le_sup_left)
  intro x hx i
  obtain rfl : x = π := hx
  obtain ⟨τ,_,he⟩ := hd i
  exact ⟨Deep.single i i (by rw [pow_one]; exact hm),P τ,⟨τ,Subgroup.mem_top _,rfl⟩,he⟩

variable [IsLocalRing R]

theorem Close.joint (hc : Close (gamma I a) P₀ P) (i₀ : ι) (ha : 2 ≤ a)
    (hπ : I = Ideal.span {π}) (hnil : IsNilpotent I) (D : Subgroup G) [D.Normal]
    (hD : D.map P₀ = gamma I 1) (hd : DiagonalInertia I π P₀ ε) :
    D.map P = gamma I 1 := by
  have hle : D.map P ≤ gamma I 1 := by
    rintro _ ⟨g,hg,rfl⟩
    have h₀ : P₀ g ∈ gamma I 1 := hD ▸ (show P₀ g ∈ D.map P₀ from ⟨g,hg,rfl⟩)
    have h₁ := (gamma I 1).mul_mem (gamma_anti (show 1 ≤ a by omega) (hc g)) h₀
    rwa [inv_mul_cancel_right] at h₁
  have h₀ : Covers I 1 (D.map P₀) := by
    rw [hD]; exact gamma_covers i₀ (nil_le_maximal hnil) le_rfl
  have h₁ := hc.covers ha D h₀
  have hd' := diagonal_marks hπ (hc.diagonal ha hd)
  exact gamma_eq_of_nilpotent hnil le_rfl hle (iterate_layers i₀
    (h₁.mono (Subgroup.map_mono le_top)) hd' h₁ (map_normal_comm_le ⊤ D P))

theorem Close.full (hc : Close (gamma I a) P₀ P) (i₀ : ι) (ha : 2 ≤ a)
    (hπ : I = Ideal.span {π}) (hnil : IsNilpotent I) {D : Subgroup G} [D.Normal]
    (hD : D.map P₀ = gamma I 1) (hε : D ≤ ε.ker) (hd : DiagonalInertia I π P₀ ε) :
    Full I P ε := by
  intro A ha'
  rw [← hc.joint i₀ ha hπ hnil D hD hd] at ha'
  obtain ⟨g,hg,hg'⟩ := ha'
  exact ⟨g,hg',hε hg⟩

end NewProof.Mixed
