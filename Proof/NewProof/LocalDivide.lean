module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalCycle

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Relative differences in a square-zero layer. We take the actual
difference of lifts, identify its image using the congruence kernel,
and use equality of determinants to prove the trace condition. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι β : Type} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  {π : R} {a r : ℕ} {σ τ : G →* GL ι R}

def correctionRatio (π : R) (a : ℕ) (σ τ : G →* GL ι R) (g : G) :=
  modRep π a τ g * (modRep π a σ g)⁻¹

theorem correctionRatio_eq_exp (hr : r ≤ a) (z : Matrix ι ι R) (g : G) :
    correctionRatio π (a+r) σ τ g =
      principalMatrixExp π a r hr (Multiplicative.ofAdd ((principalAdicMk π r).mapMatrix z)) ↔
    (principalAdicMk π (a+r)).mapMatrix ((τ g).val * (σ g)⁻¹.val) =
      (principalAdicMk π (a+r)).mapMatrix (1 + π^a • z) := by
  have h : correctionRatio π (a+r) σ τ g =
      GeneralLinearGroup.map (principalAdicMk π (a+r)) (τ g * (σ g)⁻¹) := by
    rw [map_mul, map_inv (GeneralLinearGroup.map _)]
    rfl
  have hD : principalMatrixShift π a r ((principalAdicMk π r).mapMatrix z) =
      (principalAdicMk π (a+r)).mapMatrix (π^a • z) :=
    Matrix.ext fun i j => principalAdicShift_mk π a r (z i j)
  rw [h, ← Units.val_inj]
  change (principalAdicMk π (a+r)).mapMatrix ((τ g).val * (σ g)⁻¹.val) =
      1 + principalMatrixShift π a r ((principalAdicMk π r).mapMatrix z) ↔ _
  rw [hD, map_add, map_one]

theorem correctionRatio_mul (g h : G) :
    correctionRatio π a σ τ (g*h) =
      correctionRatio π a σ τ g * (modRep π a σ g * correctionRatio π a σ τ h) * (modRep π a σ g)⁻¹ := by
  simp only [correctionRatio, map_mul, _root_.mul_inv_rev, ← mul_assoc, inv_mul_cancel_right]

theorem cycle_of_correctionRatio [IsDomain R] (hp : π ≠ 0) (hr : r ≤ a)
    (z : Cochain G ι (PrincipalAdicQuotient π r))
    (hz : ∀ g, correctionRatio π (a+r) σ τ g = principalMatrixExp π a r hr (Multiplicative.ofAdd (z g))) :
    IsMatrixCycle (modRep π r σ) z := by
  intro g h
  apply Multiplicative.ofAdd.injective
  apply principalMatrixExp_injective π a r hr hp
  rw [← hz, correctionRatio_mul, hz, hz, principalMatrixExp_conjugation,
    ← mul_assoc, mul_inv_cancel_right, ← map_mul]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace R]
  {gen : β → G}

theorem CorrectsOn.congr {z : Cochain β ι R} (hc : CorrectsOn π a r gen z σ τ) (hr : r ≤ a)
    (hi : IsAdic (principalAdicIdeal π)) (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)
    (hs : Continuous σ) (ht : Continuous τ) : modRep π a τ = modRep π a σ := by
  apply modRep_ext hi a hd ht hs
  intro i
  have hx := (correctionRatio_eq_exp (σ := σ) (τ := τ) (π := π) hr (z i) (gen i)).mpr (hc i)
  have he := congrArg (GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_right a r))) hx
  rw [principalMatrixExp_reduces, correctionRatio, map_mul, map_inv (GeneralLinearGroup.map _),
    mul_inv_eq_one] at he
  exact he

theorem CorrectsOn.divide [IsDomain R] (hp : π ≠ 0) {z : Cochain β ι R}
    (hc : CorrectsOn π a r gen z σ τ) (hr : r ≤ a) (hi : IsAdic (principalAdicIdeal π))
    (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)
    (hs : Continuous σ) (ht : Continuous τ)
    (hdet : ∀ g, GeneralLinearGroup.det (τ g) = GeneralLinearGroup.det (σ g)) :
    ∃ w : Cochain G ι (PrincipalAdicQuotient π r), CycleAt π r σ w ∧
      (∀ i, w (gen i) = modCochain π r z i) ∧
      (∀ g, correctionRatio π (a+r) σ τ g = principalMatrixExp π a r hr (Multiplicative.ofAdd (w g))) := by
  have he := hc.congr hr hi hd hs ht
  have hx (g : G) : ∃ x : Matrix ι ι (PrincipalAdicQuotient π r),
      correctionRatio π (a+r) σ τ g = principalMatrixExp π a r hr (Multiplicative.ofAdd x) := by
    have hk : correctionRatio π (a+r) σ τ g ∈ Set.range (principalMatrixExp π a r hr) := by
      apply (principalMatrixExp_range π a r hr _).mpr
      rw [correctionRatio, map_mul, map_inv (GeneralLinearGroup.map _), mul_inv_eq_one]
      exact DFunLike.congr_fun he g
    exact ⟨hk.choose.toAdd,hk.choose_spec.symm⟩
  choose w hw using hx
  have hLC : IsLocallyConstant (correctionRatio π (a+r) σ τ) :=
    ((lc_modRep hi (a+r) ht).prodMk (lc_modRep hi (a+r) hs)).comp (fun p => p.1 * p.2⁻¹)
  refine ⟨w, ⟨?_,?_,cycle_of_correctionRatio hp hr w hw⟩,?_,hw⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [hLC.eventually_eq g] with x hx
    apply Multiplicative.ofAdd.injective
    exact principalMatrixExp_injective π a r hr hp ((hw x).symm.trans (hx.trans (hw g)))
  · intro g
    apply (principalMatrixExp_det_iff π a r hr hp (w g)).mp
    rw [← hw, correctionRatio, map_mul, map_inv (GeneralLinearGroup.det : GL ι (PrincipalAdicQuotient π (a+r)) →* _), mul_inv_eq_one]
    simp only [modRep, MonoidHom.comp_apply, GeneralLinearGroup.map_det, hdet]
  · intro i
    apply Multiplicative.ofAdd.injective
    apply principalMatrixExp_injective π a r hr hp
    exact (hw (gen i)).symm.trans ((correctionRatio_eq_exp hr (z i) (gen i)).mpr (hc i))

theorem CorrectsOn.all [IsDomain R] (hp : π ≠ 0) {z : Cochain G ι R}
    (hc : CorrectsOn π a r gen (z ∘ gen) σ τ) (hr : r ≤ a) (hi : IsAdic (principalAdicIdeal π))
    (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)
    (hs : Continuous σ) (ht : Continuous τ)
    (hdet : ∀ g, GeneralLinearGroup.det (τ g) = GeneralLinearGroup.det (σ g))
    (hz : CycleAt π r σ (modCochain π r z)) : Corrects π a r z σ τ := by
  obtain ⟨w, hw, hwgen, hwval⟩ := hc.divide hp hr hi hd hs ht hdet
  have he : w = modCochain π r z :=
    IsMatrixCycle.ext hd hw.cycle hz.cycle hw.lc hz.lc hwgen
  rw [he] at hwval
  exact fun g => (correctionRatio_eq_exp hr (z g) g).mp (hwval g)

#print axioms CorrectsOn.divide
#print axioms CorrectsOn.all

end NewProof.Local
