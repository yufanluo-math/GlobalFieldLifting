module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalFramedTangent
public import NewProof.FramedOriginal
public import NewProof.FramedProper
public import TheOriginalLocalProPKernelKillsEveryIntegralRepresentationTrivialOnResidualMatrices433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 9.2 above p, using the actual entry parameters from §3.
All nearby lifts kill the common kernel of the residual maximal pro-p
quotient. No extra quotient-generation assumption is made here. -/
noncomputable section
namespace NewProof.Local
open Matrix Filter Topology IsLocalRing LiftingAudit Framed
open LiftingCharZero.PadicFixedDeterminant

variable {G R E ι k u : Type} [NontriviallyNormedField E] [Fintype u]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι]
  [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {β : G →* GL ι k} {j : k →+* ResidueField R} {ψ : G →* Rˣ} {T : Finset G}
  {σ σ₀ : G →* GL ι R} {incl : R →+* E} {π : R}
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

omit [IsTopologicalRing R] [IsTopologicalGroup G] in
theorem kernel_of_lift (hπ : principalAdicIdeal π = maximalIdeal R)
    (hi : IsAdic (maximalIdeal R)) (hs : Lifts β j ψ σ) :
    commonKernel p β ≤ σ.ker := by
  have eq : principalAdicIdeal π ^ 1 = maximalIdeal R := by rw [pow_one,hπ]
  let : CharP (PrincipalAdicQuotient π 1) p := by
    change CharP (R ⧸ principalAdicIdeal π ^ 1) p
    rw [eq]
    exact charP_of_injective_ringHom j.injective p
  let : ∀ n : ℕ, Finite (PrincipalAdicQuotient π n) := fun n => by
    change Finite (R ⧸ principalAdicIdeal π ^ n)
    rw [hπ]
    exact finite_quotient_iff.mpr ⟨n,le_rfl⟩
  let : IsAdicComplete (principalAdicIdeal π) R := hπ.symm ▸ ‹IsAdicComplete _ R›
  have hres : ∀ g : β.ker, principalIntegralMatrixLevel433 π 1 (σ g.val) = 1 := by
    intro g
    have hred := DFunLike.congr_fun hs.2.2 g.val
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.mem_ker.mp g.property,map_one] at hred
    change GeneralLinearGroup.map (Ideal.Quotient.mk (principalAdicIdeal π ^ 1)) (σ g.val) = 1
    rw [eq]
    exact hred
  have H := theOriginalLocalProPKernelKillsEveryIntegralRepresentationTrivialOnResidualMatrices433
    p π (hπ.symm ▸ hi) (σ.comp β.ker.subtype) (hs.1.comp continuous_subtype_val) hres
  rintro _ ⟨x,hx,rfl⟩
  exact H hx

variable [CompleteSpace E] [IsUltrametricDist E]

theorem padic_family [ProperSpace E] (P : EntryParameters incl β j ψ T u σ₀)
    (hT : Generates p β T) (h : IntegralBall incl π)
    (hπ : principalAdicIdeal π = maximalIdeal R) (hi : IsAdic (maximalIdeal R)) (w : ℕ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d (Fintype.card u) σ₀) := by
  let : IsAdicComplete (principalAdicIdeal π) R := hπ.symm ▸ ‹IsAdicComplete _ R›
  have hd : (Subgroup.closure (Set.range (Subtype.val : T → G) ∪
      (commonKernel p β : Set G))).topologicalClosure = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hT
  have hinj := injective_of_coordinates P.pick P.analytic (P.forward.mono fun _ h' => h'.1)
  have hn := framed_nearby P h hπ
  have hc := hn.self_of_nhds _ P.lift P.center.symm
  refine analytic_modulo h (hπ.symm ▸ hi) hd P.analytic hinj hc
    (kernel_of_lift hπ hi P.lift) ?_ w
  filter_upwards [P.forward,hn] with x hx h'
  obtain ⟨τ,hτ,he⟩ := hx.2
  exact ⟨τ,h' τ hτ he,kernel_of_lift hπ hi hτ⟩

local notation "O" => ultrametricIntegralRing433 E

omit [CompleteSpace E] in
theorem integral_ball_of_irreducible {π : O} (hp : Irreducible π) :
    IntegralBall (O).subtype π := by
  refine ⟨Subtype.val_injective,?_,?_,hp.ne_zero⟩
  · intro x
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.property⟩
  · refine lt_of_not_ge fun he => hp.not_isUnit ?_
    have hn : (π : E) ≠ 0 := fun hx => hp.ne_zero (Subtype.ext hx)
    let a : O := ⟨(π : E)⁻¹, by
      change ‖(π : E)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ he⟩
    exact ⟨⟨π,a,Subtype.ext (mul_inv_cancel₀ hn),Subtype.ext (inv_mul_cancel₀ hn)⟩,rfl⟩

theorem spectral_family [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] {j : k →+* ResidueField O} {ψ : G →* Oˣ}
    {σ₀ : G →* GL ι O} {π : O} (P : EntryParameters (O).subtype β j ψ T u σ₀)
    (hT : Generates p β T) (hp : Irreducible π)
    (hπ : maximalIdeal O = Ideal.span ({π} : Set O)) (hi : IsAdic (maximalIdeal O)) (w : ℕ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d (Fintype.card u) σ₀) := by
  let : ProperSpace E := (compact_proper E hi).2
  exact padic_family P hT (integral_ball_of_irreducible hp) hπ.symm hi w

#print axioms padic_family
#print axioms spectral_family

end NewProof.Local
