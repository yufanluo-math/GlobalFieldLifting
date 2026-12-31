module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalWildKernel
public import NewProof.LocalTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A primary tame presentation is unchanged by the Frobenius shifts
used to parametrize all finite branches. -/
noncomputable section
namespace NewProof.Local.PrimaryTame
open IsLocalRing LiftingAudit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Subgroup G} {φ τ : G} {p q : ℕ} (u : PrimaryTame P φ τ p q)

include u in
theorem shifted (z : ℤ) : PrimaryTame P (φ*τ^z) τ p q where
  dense := by
    apply top_unique
    rw [← u.dense]
    apply Subgroup.topologicalClosure_mono
    rw [Subgroup.closure_le]
    rintro g (rfl|rfl|hg)
    · have ht := Subgroup.subset_closure (Set.mem_insert_of_mem (g*τ^z)
        (Set.mem_insert τ (P:Set G)))
      have h := Subgroup.subset_closure (Set.mem_insert (g*τ^z) (insert τ (P:Set G)))
      simpa only [SetLike.mem_coe,mul_inv_cancel_right] using Subgroup.mul_mem _ h
        (Subgroup.inv_mem _ (Subgroup.zpow_mem _ ht z))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg))
  relation := by
    rw [mul_inv_rev, mul_assoc φ, (Commute.refl τ).zpow_left z |>.eq]
    simp only [mul_assoc, mul_inv_cancel_left]
    simpa only [mul_assoc] using u.relation
  primary := u.primary
  realize := by
    intro E _ _ F T ht h
    have hc : (F*(T^z)⁻¹)*T*(F*(T^z)⁻¹)⁻¹ = T^q := by
      rw [mul_inv_rev, inv_inv, mul_assoc F,
        (Commute.refl T).zpow_left z |>.inv_left |>.eq]
      simp only [mul_assoc, inv_mul_cancel_left]
      exact (mul_assoc _ _ _).symm.trans h
    obtain ⟨A,ha,hw,hf,ht⟩ := u.realize _ _ ht hc
    exact ⟨A,ha,hw,by rw [map_mul,map_zpow,hf,ht,inv_mul_cancel_right],ht⟩

open Matrix
variable {R ι : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [Fintype ι] [DecidableEq ι]
  {π : R} {σ : G →* GL ι R}

include u in
theorem residual_one (hp : Irreducible π) (hi : IsAdic (principalAdicIdeal π))
    (hs : Continuous σ) (hw : P ≤ σ.ker)
    (hf : GeneralLinearGroup.map (residue R) (σ φ) = 1)
    (ht : GeneralLinearGroup.map (residue R) (σ τ) = 1) :
    ∀ g, GeneralLinearGroup.map (residue R) (σ g) = 1 := by
  have h : modRep π 1 σ = 1 := u.unique _ _ (lc_modRep hi 1 hs)
    (IsLocallyConstant.const 1) (fun x hx => (congrArg (AuxTame.red π 1)
      (MonoidHom.mem_ker.mp (hw hx))).trans (map_one _)) (fun _ _ => rfl)
    ((first_iff_residue hp _).mpr hf) ((first_iff_residue hp _).mpr ht)
  exact fun g => (first_iff_residue hp _).mp (DFunLike.congr_fun h g)

end NewProof.Local.PrimaryTame
