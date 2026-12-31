module

public import NewProof.TruncGL

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single condition on the images of the marked elements modulo the
square of the augmentation ideal suffices for all subsequent corrections. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
variable {G : Type} [Group G] {K : Subgroup G} {A : G →* GL ι (Alg D k j)}


abbrev Kind (ι k : Type) [DecidableEq ι] [Field k] := (↥(roots ι k)) ⊕ ι

def vector (u : Kind ι k) : Matrix ι ι k :=
  Sum.elim (fun N => N.val) (fun i => single i i 1) u

def tangent (j : ℕ) (i : D) (u : Kind ι k) : Matrix ι ι (Alg D k j) :=
  var (k := k) j i • (scalar (D := D) j).mapMatrix (vector u)

theorem tangent_diag (i : D) (l : ι) :
    tangent (k := k) j i (.inr l) = single l l (var j i) := by
  change var (k := k) j i • (scalar (D := D) j).mapMatrix (single l l (1:k)) = _
  rw [RingHom.mapMatrix_apply,Matrix.map_single,map_one,smul_single,smul_eq_mul,mul_one]

theorem tangent_deep (i : D) (u : Kind ι k) :
    Deep (aug D k j) 1 (tangent j i u) := Deep.scalar (var_mem i) _

theorem red_tangent (le : j ≤ h) (i : D) (u : Kind ι k) :
    (reduce le).mapMatrix (tangent h i u) = tangent j i u := by
  ext s t
  exact map_mul (reduce (D := D) (k := k) le) (var h i) (scalar h (vector u s t))

def Marks (K : Subgroup G) (A : G →* GL ι (Alg D k j)) (hj : 2 ≤ j) : Prop :=
  ∀ (i : D) (u : Kind ι k), ∃ g ∈ K, (redGL hj (A g)).val = 1 + tangent 2 i u

namespace Marks
variable {hj : 2 ≤ j}
theorem higher (mark : Marks K A hj) {U : G →* GL ι (Alg D k h)} (le : j ≤ h)
    (he : ∀ g, redGL le (U g) = A g) : Marks K U (hj.trans le) := by
  intro i u
  obtain ⟨g,hg,eg⟩ := mark i u
  exact ⟨g,hg,by rw [← red_red hj le, he,eg]⟩

theorem term (mark : Marks K A hj) (i : D) (u : Kind ι k) :
    Term (aug D k j) 1 (K.map A) (tangent j i u) := by
  obtain ⟨g,hg,eg⟩ := mark i u
  refine ⟨tangent_deep _ _,A g,⟨_,hg,rfl⟩,?_⟩
  rw [layer_deep hj,map_sub,map_sub,map_one]
  change (redGL hj (A g)).val - 1 - (reduce hj).mapMatrix _ = 0
  rw [eg,red_tangent,add_sub_cancel_left,sub_self]

variable [NeZero p] [Module (ZMod p) k]
include p in
theorem comm (mark : Marks K A hj) (i₀ : ι)
    (triv : ∀ g ∈ K, resGL (le_trans (by decide : 1 ≤ 2) hj) (A g) = 1) :
    ⁅K.map A,K.map A⁆ = gamma (aug D k j) 2 := by
  let S := Set.range (var (k := k) j : D → Alg D k j)
  have hs : S ⊆ aug D k j := by rintro _ ⟨i,rfl⟩; exact var_mem _
  have hg : aug D k j ≤ Ideal.span S ⊔ aug D k j ^ 2 :=
    (span_variables _ _ _).le.trans le_sup_left
  have hl : K.map A ≤ principal (aug D k j) 1 := by
    rw [principal_eq_ker (residue_ker (show 1 ≤ j by omega))]
    rintro _ ⟨g,hg,rfl⟩
    exact triv _ hg
  apply marked_commutator (p := p) i₀ (residue_ker (show 1 ≤ j by omega)).le
    hs hg (layer_nilpotent _ _) hl (roots_span p i₀)
  · rintro _ ⟨i,rfl⟩ N hN
    refine ⟨(scalar j).mapMatrix N,?_,mark.term i (.inl ⟨N,hN⟩)⟩
    exact Matrix.ext fun _ _ => res_scalar (by omega : 1 ≤ j) _
  · rintro _ ⟨i,rfl⟩ l
    rw [← tangent_diag]
    exact mark.term i (.inr l)

#print axioms comm
end Marks
end NewProof.Trunc
end
