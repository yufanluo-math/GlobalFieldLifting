module

public import NewProof.BootstrapMarks
public import NewProof.DiagonalTarget

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Specialization at all the auxiliary primes, retaining the integral
basis for every diagonal test. -/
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

variable [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)]

namespace Parameters

omit [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)] [Finite (IsLocalRing.ResidueField R)] in
theorem det_aux (i : L) (e : X.prime (t i) ∉ W.init) :
    (B.determinant d A).comp (X.decomp (t i)).subtype =
      B.char.comp (A.θ.comp (X.decomp (t i)).subtype) := by
  apply MonoidHom.ext
  intro g
  have hz : ε g = 1 := ((splitting A i e) g.property).2
  rw [MonoidHom.comp_apply,det_apply,Subgroup.subtype_apply,hz,map_one,one_mul]
  rfl

omit [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)] in
theorem aux_principal (i : L) (e : X.prime (t i) ∉ W.init) (g : X.decomp (t i)) :
    B.initial A g ∈ principal (layerIdeal 𝔪 h) 1 := by
  rw [principal_eq_ker (layer_kernel 𝔪 B.pos),MonoidHom.mem_ker,initial_res]
  exact ((splitting A i e) g.property).1

theorem at_auxiliary (f : ℤ_[p] →+* R) (i : L) (e : X.prime (t i) ∉ W.init) :
    ∃ U, LocalLift (X.decomp (t i)) (B.initial A) (B.determinant d A) U := by
  obtain ⟨hφ,tφ,tτ,C,_,eτ⟩ := B.at_fresh A i e
  let D := W.tame (t i) e
  have hn := W.unity (t i) e (splitting A i e)
  change ∃ U, Integral ((B.initial A).comp (X.decomp (t i)).subtype)
    ((B.determinant d A).comp (X.decomp (t i)).subtype) U
  rw [det_aux B d A i e]
  exact B.at_tame D.tame D.coprime f hn (A.label i) _
    (A.ct.comp_continuous continuous_subtype_val) (tame_vec D A.ct) tφ tτ
    ((B.initial_lc A).comp_continuous continuous_subtype_val)
    (B.aux_principal A i e) hφ C eτ

omit [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)] in
omit [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] in
theorem pivot_diagonal (i : ι) (z : Rˣ) : ∃ a : ι → R, (pivot i z).val = diagonal a := by
  refine ⟨fun j => if j = i then z.val else 1,?_⟩
  ext j k
  by_cases h : j = k
  · subst k
    by_cases e : j = i
    · subst j
      simp [pivot_val]
    · simp [pivot_val,Matrix.single,e,Ne.symm e]
  · simp [pivot_val,Matrix.single,one_apply,h]
    grind

omit [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
theorem at_diagonal (i : L) (l : ι) (e : X.prime (t i) ∉ W.init)
    (hl : A.label i = .marked () (.inr l)) :
    ∃ U, LocalLift (X.decomp (t i)) (B.initial A) (B.determinant d A) U ∧
      DiagonalTarget X (t i) 𝔪 l B.zeta U := by
  let H := X.decomp (t i)
  let D := W.tame (t i) e
  let θ := A.θ.comp H.subtype
  let d' := B.char.comp θ
  have ct : IsLocallyConstant θ := A.ct.comp_continuous continuous_subtype_val
  obtain ⟨hφ,tφ,tτ,C,hC,eτ⟩ := B.at_fresh A i e
  let U := (MulAut.conj C).toMonoidHom.comp ((pivotHom l).comp d')
  let V := GeneralLinearGroup.map (proj 𝔪 h) C
  let P := (MulAut.conj V).toMonoidHom.comp
      ((GeneralLinearGroup.map (proj 𝔪 h)).comp ((pivotHom l).comp d'))
  have hu (g) : U g = C * pivot l (B.char (θ g)) * C⁻¹ := rfl
  have hv (g) : P g = V * GeneralLinearGroup.map (proj 𝔪 h) (pivot l (B.char (θ g))) * V⁻¹ := rfl
  have hτ : B.char (θ (localTame X (t i))) = B.zeta := by
    change B.char (A.θ (X.τ (t i))) = _
    rw [tτ,hl,Shape.value,char_axis]
  have eq : (B.initial A).comp H.subtype = P := by
    refine D.tame.unique _ _ ((B.initial_lc A).comp_continuous continuous_subtype_val)
      (ct.comp (fun x => V * GeneralLinearGroup.map (proj 𝔪 h)
        (pivot l (B.char x)) * V⁻¹)) ?_ ?_ ?_ ?_
    · have hp : (p:trunc 𝔪 h) ∈ layerIdeal 𝔪 h := by
        rw [← map_natCast (proj 𝔪 h)]; exact Ideal.mem_map_of_mem _ B.p_mem
      exact D.tame.kill D.coprime hp (layer_nilpotent _ _)
        ((B.initial_lc A).comp_continuous continuous_subtype_val) (B.aux_principal A i e)
    · intro g hg
      have hz : θ g = 1 := (tame_vec D A.ct) hg
      rw [MonoidHom.mem_ker,hv,hz,map_one,pivot_one,map_one,mul_one,mul_inv_cancel]
    · have ef : θ (localFrob X (t i)) = 1 := tφ
      rw [hv,ef,map_one,pivot_one,map_one,mul_one,mul_inv_cancel]
      exact hφ
    · rw [hv,hτ]
      rw [hl,Shape.inertia,put_first] at eτ
      exact eτ
  refine ⟨U,?_,C,?_,?_,?_⟩
  · change Integral ((B.initial A).comp H.subtype) ((B.determinant d A).comp H.subtype) U
    rw [eq,det_aux B d A i e]
    exact (pivot_integral l (ct.comp B.char)).conj C
  · rw [principal_eq_ker (q := IsLocalRing.residue R) IsLocalRing.ker_residue]
    exact hC
  · rw [hu,hτ]
  · intro g
    rw [hu]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    exact pivot_diagonal l _

#print axioms at_auxiliary
#print axioms at_diagonal
end Parameters
end NewProof.Bootstrap
end
