module

public import NewProof.BootstrapTame
public import NewProof.FirstBuild
public import NewProof.MixedHeights

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The actual finite representation and the full determinant.
Use the image of the determinant itself as the external coordinate,
so its kernel is not silently replaced by a smaller subgroup. -/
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

namespace Parameters

def initial (B : Parameters R π p r h) (A : State W Unit t h) :
    G →* GL ι (trunc 𝔪 h) := B.put.comp A.A

def determinant (B : Parameters R π p r h) (d : E →* Rˣ) (A : State W Unit t h) :
    G →* Rˣ := (d.comp ε) * B.char.comp A.θ

omit [Finite (IsLocalRing.ResidueField R)] in
theorem det_apply (g : G) :
    B.determinant d A g = d (ε g) * B.char (A.θ g) := rfl

theorem initial_lc : IsLocallyConstant (B.initial A) := A.lc.comp B.put

theorem initial_supp : X.Supported (places X t) (B.initial A) := by
  intro b hb g hg
  rw [initial,MonoidHom.comp_apply,A.supp b hb _ hg,map_one]

theorem initial_res (g : G) :
    GeneralLinearGroup.map (res 𝔪 W.hh) (B.initial A g) = ρ g :=
  (B.put_res _).trans (A.residual g)

theorem initial_det (hd : ∀ g, umap (proj 𝔪 h) (d (ε g)) =
    GeneralLinearGroup.det (GeneralLinearGroup.map B.const (ρ g))) (g : G) :
    GeneralLinearGroup.det (B.initial A g) = umap (proj 𝔪 h) (B.determinant d A g) := by
  rw [initial,MonoidHom.comp_apply,put,GeneralLinearGroup.map_det,A.det,delta,det_apply,
    map_mul,map_mul,hd]
  apply congrArg₂ (· * ·)
  · exact (GeneralLinearGroup.map_det B.eval _).symm.trans
      (congrArg GeneralLinearGroup.det (B.put_constant (ρ g)))
  · exact B.put_torus _

omit [Finite (IsLocalRing.ResidueField R)] in
theorem determinant_lc : IsLocallyConstant (B.determinant d A) :=
  (W.ext.comp d).mul (A.ct.comp B.char)

omit [Finite (IsLocalRing.ResidueField R)] in
theorem determinant_supp : X.Supported (places X t) (B.determinant d A) := by
  intro b hb g hg
  rw [det_apply,W.ext_ram b (fun e => hb (A.old e)) g hg,A.supt b hb g hg,
    map_one,map_one,one_mul]

omit [Finite (IsLocalRing.ResidueField R)] in
theorem finite_det [CompactSpace G] : Finite (B.determinant d A).range :=
  (B.determinant_lc d A).range_finite.to_subtype

omit [Finite (IsLocalRing.ResidueField R)] in
theorem range_lc : IsLocallyConstant (B.determinant d A).rangeRestrict := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(B.determinant_lc d A).eventually_eq g] with x hx
  exact Subtype.ext hx

omit [Finite (IsLocalRing.ResidueField R)] in
theorem range_supp : X.Supported (places X t) (B.determinant d A).rangeRestrict :=
  fun b hb g hg => Subtype.ext (B.determinant_supp d A b hb g hg)

theorem at_site (i : L) (g : X.decomp (t i)) :
    B.initial A g = B.put (A.localRep i g) :=
  congrArg B.put ((A.agree i g).symm.trans (red_self _))

include A in
omit [Finite (IsLocalRing.ResidueField R)] in
theorem splitting (i : L) (e : X.prime (t i) ∉ W.init) :
    X.Split (ρ.ker ⊓ ε.ker) (t i) := ((A.target i).fresh e).1

theorem at_fresh (i : L) (e : X.prime (t i) ∉ W.init) :
    B.initial A (X.φ (t i)) = 1 ∧
    A.θ (X.φ (t i)) = 1 ∧ A.θ (X.τ (t i)) = (A.label i).value (p^r) ∧
    ∃ C : GL ι R, GeneralLinearGroup.map (IsLocalRing.residue R) C = 1 ∧
      let V := GeneralLinearGroup.map (proj 𝔪 h) C
      B.initial A (X.τ (t i)) = V * B.put ((A.label i).inertia B.pos) * V⁻¹ := by
  obtain ⟨_,_,hf,hφ,hτ,C,hc,he⟩ := (A.target i).fresh e
  obtain ⟨U,hu⟩ := lift_matrix B.pos (B.put C)
  refine ⟨(B.at_site A i (localFrob X (t i))).trans ?_,hφ,hτ,U,?_,?_⟩
  · rw [hf,map_one]
  · change GeneralLinearGroup.map (res 𝔪 B.pos) (GeneralLinearGroup.map (proj 𝔪 h) U) = 1
    rw [hu,put_res]
    exact (principal_iff _).mp hc
  · refine (B.at_site A i (localTame X (t i))).trans ?_
    rw [he,map_mul,map_mul,map_inv,hu]

#print axioms initial_det
#print axioms at_fresh
end Parameters
end NewProof.Bootstrap
end
