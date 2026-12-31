module

public import NewProof.LocalPresentation
public import NewProof.LocalFixedInertia

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Trivial residual restriction kills every subgroup whose finite
images have order prime to p. This compares tame presentations even
when the supplied wild kernels have not been identified. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing Graded LiftingAudit

variable {G R ι : Type} [Group G] [TopologicalSpace G] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι] {π : R}
  {p q : ℕ} {φ τ : G} {σ ρ : G →* GL ι R} {W : Subgroup G}

omit [Group G] [TopologicalSpace G] in
theorem first_iff_residue (hp : Irreducible π) (X : GL ι R) :
    AuxTame.red π 1 X = 1 ↔ GeneralLinearGroup.map (residue R) X = 1 := by
  change GeneralLinearGroup.map (Ideal.Quotient.mk (principalAdicIdeal π ^ 1)) X = 1 ↔ _
  rw [pow_one,show principalAdicIdeal π = maximalIdeal R from hp.maximalIdeal_eq.symm]
  rfl

variable [TopologicalSpace R] [IsAdicComplete (principalAdicIdeal π) R]
  [Finite (ResidueField R)]

omit [TopologicalSpace R] [IsAdicComplete (principalAdicIdeal π) R] in
theorem finite_levels (hp : Irreducible π) (m : ℕ) :
    Finite (PrincipalAdicQuotient π m) := by
  change Finite (R ⧸ principalAdicIdeal π ^ m)
  rw [show principalAdicIdeal π = maximalIdeal R from hp.maximalIdeal_eq.symm]
  exact finite_quotient_iff.mpr ⟨m,le_rfl⟩

theorem wild_kernel [CharP (ResidueField R) p] (hp : Irreducible π)
    (hi : IsAdic (principalAdicIdeal π)) (hq : p.Coprime q)
    (hw : ∀ {E : Type} [Group E] [Finite E] (A : G →* E), IsLocallyConstant A →
      ∀ g ∈ W, ∃ r : ℕ, A g ^ (q^r) = 1)
    (hs : Continuous σ) (hr : ∀ g ∈ W, GeneralLinearGroup.map (residue R) (σ g) = 1) :
    W ≤ σ.ker := by
  have hπ : principalAdicIdeal π = maximalIdeal R := hp.maximalIdeal_eq.symm
  have hchar : (p:R) ∈ principalAdicIdeal π := by
    rw [hπ,← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
  let : ∀ n, Finite (PrincipalAdicQuotient π n) := finite_levels hp
  intro g hg
  have hkill (m : ℕ) : AuxTame.red π (m+1) (σ g) = 1 := by
    let I := principalAdicIdeal π
    have hl : RingHom.ker (red I (Nat.succ_pos m)) = layerIdeal I (m+1) := by
      simpa only [pow_one] using layer_kernel_pow I (Nat.succ_pos m)
    have hA : modRep π (m+1) σ g ∈ principal (layerIdeal I (m+1)) 1 := by
      rw [principal_eq_ker hl,MonoidHom.mem_ker]
      exact (first_iff_residue hp _).mpr (hr g hg)
    have hp' : (p:trunc I (m+1)) ∈ layerIdeal I (m+1) := by
      rw [← map_natCast (proj I (m+1))]
      exact Ideal.mem_map_of_mem _ hchar
    obtain ⟨a,ha⟩ := Mixed.principal_exponent hA hp' (layer_nilpotent _ _)
    obtain ⟨b,hb⟩ := hw _ (lc_modRep hi (m+1) hs) g hg
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by rwa [(hq.pow a b).gcd_eq_one] at hd))
  apply Mixed.unit_ext (principalAdicIdeal π)
  intro m
  exact (AuxTame.red_one_weaken (Nat.le_succ m) (hkill m)).trans (map_one _).symm

theorem tame_equal (hp : Irreducible π) (hi : IsAdic (principalAdicIdeal π))
    (T : Mixed.Tame G φ τ q) (hs : Continuous σ) (hc : Continuous ρ)
    (hw : T.W ≤ σ.ker) (hw' : T.W ≤ ρ.ker) (hf : σ φ = ρ φ) (ht : σ τ = ρ τ) :
    σ = ρ := by
  let : ∀ n, Finite (PrincipalAdicQuotient π n) := finite_levels hp
  apply MonoidHom.ext
  intro g
  apply Mixed.unit_ext (principalAdicIdeal π)
  intro m
  have he : modRep π m σ = modRep π m ρ := T.unique _ _ (lc_modRep hi m hs)
    (lc_modRep hi m hc) (fun x hx => (congrArg (AuxTame.red π m) (MonoidHom.mem_ker.mp
      (hw hx))).trans (map_one _)) (fun x hx => (congrArg (AuxTame.red π m)
      (MonoidHom.mem_ker.mp (hw' hx))).trans (map_one _)) (congrArg (AuxTame.red π m) hf)
    (congrArg (AuxTame.red π m) ht)
  exact DFunLike.congr_fun he g

end NewProof.Local
