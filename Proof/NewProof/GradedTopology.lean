module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.GradedApprox
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Closure in the actual ideal-adic topology of the matrix unit group. -/
noncomputable section
namespace NewProof.Graded
open Matrix Topology Filter IsLocalRing
open scoped commutatorElement
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {r s : ℕ} {H D : Subgroup (GL ι R)}
variable [TopologicalSpace R]

theorem tendsto_entries (ha : IsAdic I) (a : ℕ → GL ι R) (h : ∀ n, a n ∈ principal I n) :
    Tendsto (fun n => (a n).val) atTop (𝓝 (1 : Matrix ι ι R)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply (ha.hasBasis_nhds _).tendsto_right_iff.mpr
  intro m _
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ⟨_,mem_principal.mp (principal_anti hn (h n)) i j, by
    rw [Matrix.sub_apply]; exact add_sub_cancel _ _⟩

theorem tendsto_principal (ha : IsAdic I) (a : ℕ → GL ι R) (h : ∀ n, a n ∈ principal I n) :
    Tendsto a atTop (𝓝 1) := by
  let M := Matrix ι ι R
  let e : M × Mᵐᵒᵖ ≃ₜ M × M :=
    (Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm
  have hf := e.isInducing.comp (Units.isInducing_embedProduct (M := M))
  apply hf.tendsto_nhds_iff.mpr
  exact (tendsto_entries ha a h).prodMk_nhds (tendsto_entries ha (fun n => (a n)⁻¹)
    (fun n => (principal I n).inv_mem (h n)))

variable [IsTopologicalRing R]

theorem principal_closed (ha : IsAdic I) (r : ℕ) :
    IsClosed (principal (ι := ι) I r : Set (GL ι R)) := by
  have hc : IsClosed (↑(I ^ r) : Set R) :=
    (I ^ r).toAddSubgroup.isClosed_of_isOpen
      ((I ^ r).toAddSubgroup.isOpen_of_mem_nhds (ha.hasBasis_nhds_zero.mem_of_mem (i := r) trivial))
  have he : (principal (ι:=ι) I r : Set (GL ι R)) =
      {A | ∀ i j, A.val i j - (1 : Matrix ι ι R) i j ∈ I ^ r} :=
    by
      apply Set.ext; intro A
      exact mem_principal (A:=A) (I:=I) (r:=r)
  rw [he, Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  exact hc.preimage ((Units.continuous_val.matrix_elem i j).sub continuous_const)

theorem gamma_closed [T2Space R] (ha : IsAdic I) (r : ℕ) :
    IsClosed (gamma (ι := ι) I r : Set (GL ι R)) := by
  rw [gamma, Subgroup.coe_inf]
  refine (principal_closed ha r).inter ?_
  have he : ((GeneralLinearGroup.det (n:=ι) (R:=R)).ker : Set (GL ι R)) = {A | A.val.det = 1} :=
    by
      apply Set.ext; intro A
      change GeneralLinearGroup.det A = 1 ↔ A.val.det = 1
      exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  rw [he]
  exact isClosed_eq Units.continuous_val.matrix_det continuous_const

theorem gamma_le_closure (ha : IsAdic I) (hr : 1 ≤ r) (hle : H ≤ gamma I r)
    (h : AllLayers I r H) : gamma I r ≤ H.topologicalClosure := by
  intro A hA
  choose b hb he using approximate hr hle h hA
  have ht := tendsto_principal ha (fun n => (b n)⁻¹*A) (fun n => gamma_principal (he n))
  have ht' : Tendsto b atTop (𝓝 A) := by
    simpa using ht.inv.const_mul A
  exact mem_closure_of_tendsto ht' (Eventually.of_forall hb)

theorem closure_eq_gamma [T2Space R] (ha : IsAdic I) (hr : 1 ≤ r) (hle : H ≤ gamma I r)
    (h : AllLayers I r H) : H.topologicalClosure = gamma I r :=
  le_antisymm (H.topologicalClosure_minimal hle (gamma_closed ha r)) (gamma_le_closure ha hr hle h)

theorem self_comm_closure [T2Space R] (i₀ : ι) (ha : IsAdic I)
    (hle : H ≤ principal I 1) (hh : Covers I 1 H) (hm : Diagonals I 1 H) :
    (⁅H,H⁆).topologicalClosure = gamma I 2 :=
  closure_eq_gamma (r:=2) (H:=⁅H,H⁆) ha (by decide) (self_comm_le hle) (self_comm_layers i₀ hh hm)

variable [IsLocalRing R]

theorem comm_closure [T2Space R] (i₀ : ι) (ha : IsAdic I) (hI : I ≤ maximalIdeal R)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : H ≤ principal I r)
    (hh : Covers I r H) (hm : Diagonals I r H) :
    (⁅H,gamma (ι := ι) I s⁆).topologicalClosure = gamma I (r+s) :=
  closure_eq_gamma ha (by omega) (comm_le_gamma hle gamma_principal)
    (comm_layers i₀ hI hr hs hh hm)

theorem normalized_closed (i₀ : ι) (ha : IsAdic I) (hI : I ≤ maximalIdeal R)
    (hdle : D ≤ gamma I 1) (hc : IsClosed (D : Set (GL ι R)))
    (hh : Covers I 1 H) (hm : Diagonals I 1 H)
    (hsurj : ∀ A ∈ gamma I 1, ∃ B ∈ D, B⁻¹*A ∈ gamma I 2)
    (hn : H ≤ Subgroup.normalizer (D : Set (GL ι R))) :
    D = gamma I 1 := by
  have hl := iterate_layers i₀ hh hm (normalized_of_surj i₀ hI hsurj) (comm_le_of_normalized hn)
  exact le_antisymm hdle ((gamma_le_closure ha le_rfl hdle hl).trans
    (D.topologicalClosure_minimal le_rfl hc))

end NewProof.Graded
