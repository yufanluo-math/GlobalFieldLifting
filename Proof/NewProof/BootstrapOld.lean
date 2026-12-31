module

public import NewProof.BootstrapMarks

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Changing the prolongation of an old prime preserves the local
condition. This lets us keep exactly the original embeddings, including
the point of the framed deformation space chosen at a prime above p. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R

variable [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
  [CharP (IsLocalRing.ResidueField R) p] {q : ℕ}

open NewProof.Inertia NewProof.Mixed Finset
variable {G P Y Γ E L : Type} [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E]
    [DecidableEq P] {X : Sites G P Y} {σ : G →* Γ} {ε : G →* E}
    {ρ : G →* GL ι (IsLocalRing.ResidueField R)}
    {W : Base X σ ρ ε p r h} [Fintype L] {t : L → Y}
    (B : Parameters R π p r h) (d : E →* Rˣ) (A : State W Unit t h)


def Change (X : Sites G P Y) : Prop :=
  ∀ b c, X.prime b = X.prime c → ∃ x : G, ∀ g ∈ X.decomp b, x*g*x⁻¹ ∈ X.decomp c

namespace Parameters

omit [Finite (IsLocalRing.ResidueField R)] in
theorem constant_at (b : Y) (hb : X.prime b ∈ W.init) (hc : Change X) :
    X.Split A.θ.ker b ∧ ∃ C ∈ principal (ι:=ι) (aug Unit κ h) 1,
      ∀ g : X.decomp b, A.A g = C * conGL Unit h (ρ g) * C⁻¹ := by
  obtain ⟨i,_,ei⟩ := mem_image.mp (A.old hb)
  obtain ⟨x,hx⟩ := hc b (t i) ei.symm
  have hi : X.prime (t i) ∈ W.init := (show X.prime (t i) = X.prime b from ei).symm ▸ hb
  obtain ⟨sp,V,hV,hv⟩ := (A.target i).old hi
  let D := conGL Unit h (ρ x)
  let C := (A.A x)⁻¹ * V * D
  refine ⟨?_,C,?_,?_⟩
  · intro g hg
    have e : A.θ (x*g*x⁻¹) = 1 := sp (hx g hg)
    rw [map_mul,map_mul,map_inv,mul_comm (A.θ x),mul_inv_cancel_right] at e
    exact e
  · rw [principal_iff W.hh]
    dsimp only [C,D]
    rw [map_mul,map_mul,map_inv,A.residual,(principal_iff W.hh).mp hV,res_con,mul_one,
      inv_mul_cancel]
  · intro g
    let y : X.decomp (t i) := ⟨x*g*x⁻¹,hx _ g.property⟩
    have e := (A.agree i y).symm.trans ((red_self _).trans (hv y))
    change A.A (x*g*x⁻¹) = V * conGL Unit h (ρ (x*g*x⁻¹)) * V⁻¹ at e
    rw [map_mul,map_mul,map_inv,map_mul ρ,map_mul ρ,map_inv ρ,map_mul,map_mul,map_inv] at e
    have e' := congrArg (fun T => (A.A x)⁻¹ * T * A.A x) e
    dsimp only [C,D]
    simp only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,
      inv_mul_cancel,mul_one] at e' ⊢
    exact e'

omit [Finite (IsLocalRing.ResidueField R)] in
theorem original_split (b : Y) (hb : X.prime b ∈ W.init) (hc : Change X) :
    X.Split A.θ.ker b := (constant_at A b hb hc).1

theorem at_original (b : Y) (hb : X.prime b ∈ W.init) (hc : Change X)
    (U : X.decomp b →* GL ι R)
    (hs : Integral ((GeneralLinearGroup.map B.const).comp (ρ.comp (X.decomp b).subtype))
      ((d.comp ε).comp (X.decomp b).subtype) U) :
    ∃ C ∈ principal (ι:=ι) 𝔪 1, ∃ V : X.decomp b →* GL ι R,
      LocalLift (X.decomp b) (B.initial A) (B.determinant d A) V ∧
      ∀ g, V g = C*U g*C⁻¹ := by
  obtain ⟨sp,C,hc',he⟩ := constant_at A b hb hc
  obtain ⟨V,hV⟩ := lift_matrix B.pos (B.put C)
  have eq : (B.initial A).comp (X.decomp b).subtype =
      (MulAut.conj (GeneralLinearGroup.map (proj 𝔪 h) V)).toMonoidHom.comp
        ((GeneralLinearGroup.map B.const).comp (ρ.comp (X.decomp b).subtype)) := by
    apply MonoidHom.ext
    intro g
    change B.put (A.A g) = _
    rw [he,map_mul,map_mul,map_inv,put_constant,hV]
    rfl
  have deteq : (B.determinant d A).comp (X.decomp b).subtype =
      (d.comp ε).comp (X.decomp b).subtype := by
    apply MonoidHom.ext
    intro g
    have hz : A.θ g = 1 := sp g.property
    change d (ε g)*B.char (A.θ g) = d (ε g)
    rw [hz,map_one,mul_one]
  refine ⟨V,?_,(MulAut.conj V).toMonoidHom.comp U,?_,fun _ => rfl⟩
  · rw [principal_eq_ker (q := IsLocalRing.residue R) IsLocalRing.ker_residue]
    change GeneralLinearGroup.map (res 𝔪 B.pos) (GeneralLinearGroup.map (proj 𝔪 h) V) = 1
    rw [hV,put_res]
    exact (principal_iff _).mp hc'
  · change Integral ((B.initial A).comp (X.decomp b).subtype)
      ((B.determinant d A).comp (X.decomp b).subtype) _
    rw [eq,deteq]
    exact hs.conj V

#print axioms at_original
end Parameters
end NewProof.Bootstrap
end
