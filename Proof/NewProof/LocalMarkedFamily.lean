module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalWildKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 9.4 at marked places. Fixing the integral conjugacy class of
the tame generator suffices to fix the integral inertia class when the
residual representation is unramified. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing LiftingAudit

variable {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [Finite (ResidueField R)]
  [IsAdicComplete (maximalIdeal R) R] {π : R} {p q : ℕ} [CharP (ResidueField R) p]
  {φ τ : G} {σ ρ : G →* GL ι R} {H : Subgroup G}

omit [IsTopologicalRing R] in
theorem tame_inertia_equal (D : Presentation H φ τ q) (hq : p.Coprime q)
    (hp : Irreducible π) (hi : IsAdic (maximalIdeal R))
    (hs : Continuous σ) (hc : Continuous ρ)
    (hr : ∀ g ∈ H, GeneralLinearGroup.map (residue R) (σ g) = 1)
    (hr' : ∀ g ∈ H, GeneralLinearGroup.map (residue R) (ρ g) = 1)
    (ht : σ τ = ρ τ) : ∀ g ∈ H, σ g = ρ g := by
  have hπ : principalAdicIdeal π = maximalIdeal R := hp.maximalIdeal_eq.symm
  let : IsAdicComplete (principalAdicIdeal π) R := hπ.symm ▸ ‹IsAdicComplete _ R›
  have hw : D.W ≤ σ.ker := wild_kernel hp (hπ.symm ▸ hi) hq
    (fun _ => D.wild_order _) hs (fun g hg => hr g (D.wild hg))
  have hw' : D.W ≤ ρ.ker := wild_kernel hp (hπ.symm ▸ hi) hq
    (fun _ => D.wild_order _) hc (fun g hg => hr' g (D.wild hg))
  have h : H ≤ σ.eqLocus ρ := by
    rw [← D.tame]
    apply Subgroup.topologicalClosure_minimal _ _ (isClosed_eq hs hc)
    rw [Subgroup.closure_le]
    rintro g (rfl|hg)
    · exact ht
    · exact (show σ g = 1 from hw hg).trans (show ρ g = 1 from hw' hg).symm
  exact fun _ hg => h hg

variable [Nonempty ι] [CharZero R] [H.Normal]

theorem marked_inertia (D : Presentation H φ τ q) (u : Unramified H φ) (hq : p.Coprime q)
    (hp : Irreducible π) (hi : IsAdic (maximalIdeal R)) (w : ℕ) (V : GL ι R) :
    ∃ d, w ≤ d ∧ ∀ σ : G →* GL ι R, Continuous σ →
      (∀ g ∈ H, GeneralLinearGroup.map (residue R) (σ g) = 1) →
      (∃ C : GL ι R, σ τ = C * V * C⁻¹) →
      Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  by_cases h : ∃ ρ : G →* GL ι R, Continuous ρ ∧
      (∀ g ∈ H, GeneralLinearGroup.map (residue R) (ρ g) = 1) ∧
      (∃ C : GL ι R, ρ τ = C * V * C⁻¹)
  · obtain ⟨ρ,hc,hr',C₀,ht'⟩ := h
    obtain ⟨d,hd,hh⟩ := fixed_inertia u hp hi w (Inertia.restriction H ρ)
    refine ⟨d,hd,?_⟩
    rintro σ hs hr ⟨C,ht⟩
    let U := C * C₀⁻¹
    let η := Frame.representation U ρ
    have he : Continuous η := (continuous_const.mul hc).mul continuous_const
    have he' : ∀ g ∈ H, GeneralLinearGroup.map (residue R) (η g) = 1 := by
      intro g hg
      change GeneralLinearGroup.map _ (U * ρ g * U⁻¹) = 1
      rw [map_mul,map_mul,map_inv,hr' g hg,mul_one,mul_inv_cancel]
    have heq : σ τ = η τ := by
      change σ τ = C * C₀⁻¹ * ρ τ * (C * C₀⁻¹)⁻¹
      rw [ht,ht',_root_.mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc,
        inv_mul_cancel_right,mul_assoc C (C₀⁻¹),inv_mul_cancel_left]
    exact hh σ hs ⟨U,fun g => tame_inertia_equal D hq hp hi hs he hr he' heq g.val g.property⟩
  · exact ⟨w,le_rfl,fun σ hs hr ht => (h ⟨σ,hs,hr,ht⟩).elim⟩

end NewProof.Local
