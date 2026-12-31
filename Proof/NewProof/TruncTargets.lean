module

public import NewProof.TruncState

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transport of the local conditions, first along a change of basis
and then along any specialization. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]
variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D] [Fintype L]
    {t : L → B} {b : B} {θ : G →* Vec D (p^r)} {u : Shape D ι k h}
    {V : X.decomp b →* GL ι (Alg D k h)}


omit [DecidableEq P] [Fact p.Prime] [CharP k p] [Fintype D] [DecidableEq D] in
theorem principal_iff (hh : 1 ≤ h) {C : GL ι (Alg D k h)} :
    C ∈ principal (aug D k h) 1 ↔ resGL hh C = 1 := by
  rw [principal_eq_ker (residue_ker hh)]
  rfl

def byMatrix (C : GL ι (Alg D k h)) (V : X.decomp b →* GL ι (Alg D k h)) :=
  (MulAut.conj C).toMonoidHom.comp V

omit [DecidableEq P] in
theorem Target.conj (F : Target W θ b u V) {C : GL ι (Alg D k h)}
    (hc : C ∈ principal (aug D k h) 1) : Target W θ b u (byMatrix C V) := by
  have e (x) : byMatrix C V x = C * V x * C⁻¹ := rfl
  refine ⟨F.lc.comp (fun Z => C*Z*C⁻¹),?_,?_,?_⟩
  · intro x
    rw [e,map_mul,map_mul,map_inv,mul_comm _ (GeneralLinearGroup.det (V x)),
      mul_inv_cancel_right,F.det]
  · intro init
    obtain ⟨sp,U,hU,hu⟩ := F.old init
    refine ⟨sp,C*U,Subgroup.mul_mem _ hc hU,fun x => ?_⟩
    rw [e,hu,_root_.mul_inv_rev]
    simp [mul_assoc]
  · intro out
    obtain ⟨sp,hw,hφ,hf,ht,U,hU,hu⟩ := F.fresh out
    refine ⟨sp,?_,?_,hf,ht,C*U,Subgroup.mul_mem _ hc hU,?_⟩
    · intro g hg
      rw [MonoidHom.mem_ker,e,MonoidHom.mem_ker.mp (hw hg),mul_one,mul_inv_cancel]
    · rw [e,hφ,mul_one,mul_inv_cancel]
    · rw [e,hu,_root_.mul_inv_rev]; simp [mul_assoc]

variable [DecidableEq I] [Fintype I]

omit [DecidableEq P] [DecidableEq D] [TopologicalSpace G] in
theorem spec_delta (s : Finset I) (θ' : G →* Vec (D × I) (p^r))
    (hh : 1 ≤ h) (hr : h ≤ p^r) (g : G) :
    umap (specialize h s) (delta hh hr g ρ θ') =
      delta hh hr g ρ ((merge (p^r) D s).comp θ') := by
  unfold delta
  rw [map_mul,spec_torus]
  have he := GeneralLinearGroup.map_det (specialize h s) (conGL (D × I) h (ρ g))
  exact congrArg (· * torus D k hh hr (merge (p^r) D s (θ' g)))
    (he.symm.trans (congrArg _ (specGL_con s (ρ g))))

omit [DecidableEq P] in
theorem Target.select {θ' : G →* Vec (D × I) (p^r)} {v : Shape (D × I) ι k h}
    {U : X.decomp b →* GL ι (Alg (D × I) k h)}
    (F : Target W θ' b v U) (s : Finset I) :
    Target W ((merge (p^r) D s).comp θ') b (v.select s) ((specGL h s).comp U) := by
  have hc {C : GL ι (Alg (D × I) k h)} (hc : C ∈ principal (aug (D × I) k h) 1) :
      specGL h s C ∈ principal (aug D k h) 1 := by
    rw [principal_iff W.hh,res_specGL]
    exact (principal_iff W.hh).mp hc
  refine ⟨F.lc.comp (specGL h s),?_,?_,?_⟩
  · intro x
    exact (GeneralLinearGroup.map_det (specialize h s) (U x)).trans
      ((congrArg (umap (specialize h s)) (F.det x)).trans (spec_delta s θ' _ _ _))
  · intro init
    obtain ⟨sp,C,hC,hu⟩ := F.old init
    refine ⟨?_,specGL h s C,hc hC,fun x => ?_⟩
    · intro g hg
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (sp hg),map_one]
    · rw [MonoidHom.comp_apply,hu,map_mul,map_mul,map_inv,specGL_con]
  · intro out
    obtain ⟨sp,hw,hφ,hf,ht,C,hC,hu⟩ := F.fresh out
    refine ⟨sp,?_,?_,?_,?_,specGL h s C,hc hC,?_⟩
    · intro g hg
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hw hg),map_one]
    · rw [MonoidHom.comp_apply,hφ,map_one]
    · rw [MonoidHom.comp_apply,hf,map_one]
    · rw [MonoidHom.comp_apply,ht,Shape.spec_value]
    · rw [MonoidHom.comp_apply,hu,map_mul,map_mul,map_inv,Shape.spec_inertia]

#print axioms Target.conj
#print axioms Target.select
end NewProof.Trunc
end
