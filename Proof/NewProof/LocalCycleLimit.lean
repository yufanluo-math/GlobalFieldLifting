module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalDivide

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! All finite precisions give one integral continuous trace-zero cocycle.
The choice of starting depth and of perturbed lift at each precision
is arbitrary. Their compatibility after division follows from uniqueness
on the generators. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι β : Type} [CommRing R] {π : R}
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
  {σ : G →* GL ι R} {gen : β → G} {z : Cochain G ι R}

section Complete

variable [IsAdicComplete (principalAdicIdeal π) R]

theorem principal_ext {x y : R} (h : ∀ r, principalAdicMk π r x = principalAdicMk π r y) :
    x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := principalAdicIdeal π)).mpr
  exact fun r => SModEq.sub_mem.mpr
    (by simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp (h r))

theorem principal_matrix_ext {X Y : Matrix ι ι R}
    (h : ∀ r, (principalAdicMk π r).mapMatrix X = (principalAdicMk π r).mapMatrix Y) :
    X = Y := Matrix.ext fun i j =>
  principal_ext (π := π) fun r => congrArg (fun A => A i j) (h r)

theorem principal_complete (z : ∀ r, PrincipalAdicQuotient π r)
    (hz : ∀ {a r} (h : a ≤ r), principalAdicReduce π h (z r) = z a) :
    ∃ x : R, ∀ r, principalAdicMk π r x = z r := by
  choose f hf using fun r => Ideal.Quotient.mk_surjective (z r)
  have hfg : ∀ {a r : ℕ}, a ≤ r →
      f a ≡ f r [SMOD ((principalAdicIdeal π)^a • ⊤ : Submodule R R)] := by
    intro a r h
    have he : principalAdicMk π a (f a) = principalAdicMk π a (f r) :=
      (hf a).trans (((congrArg (principalAdicReduce π h) (hf r)).trans (hz h)).symm)
    exact SModEq.sub_mem.mpr
      (by simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp he)
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' f hfg
  refine ⟨x, fun r => Eq.trans ?_ (hf r)⟩
  symm
  apply Ideal.Quotient.eq.mpr
  simpa only [smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.mp (hx r)

end Complete

variable [TopologicalSpace R]

structure IntegralCycle (σ : G →* GL ι R) (z : Cochain G ι R) : Prop where
  continuous : Continuous z
  tr : ∀ g, (z g).trace = 0
  cycle : IsMatrixCycle σ z

theorem IntegralCycle.mod (hi : IsAdic (principalAdicIdeal π)) (hz : IntegralCycle σ z)
    (r : ℕ) : CycleAt π r σ (modCochain π r z) where
  lc := lc_modCochain hi r hz.continuous
  tr g := by rw [modCochain, ← map_trace, hz.tr, map_zero]
  cycle := hz.cycle.map _

theorem integralCycle_iff [IsAdicComplete (principalAdicIdeal π) R]
    (hi : IsAdic (principalAdicIdeal π)) :
    IntegralCycle σ z ↔ ∀ r, CycleAt π r σ (modCochain π r z) := by
  refine ⟨fun hz => hz.mod hi, fun hz => ⟨continuous_of_lc_modCochain hi
    (fun a => (hz a).lc),?_,?_⟩⟩
  · intro g
    apply principal_ext (π := π)
    intro r
    rw [map_zero, map_trace]
    exact (hz r).tr g
  · intro g h
    apply principal_matrix_ext (π := π)
    intro r
    rw [map_add, map_mul, map_mul]
    have he := (hz r).cycle g h
    rw [modRep, MonoidHom.comp_apply, ← map_inv (GeneralLinearGroup.map _)] at he
    exact he

variable [IsTopologicalGroup G]
  (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)

include hd in
theorem integral_cycle_ext [IsAdicComplete (principalAdicIdeal π) R]
    (hi : IsAdic (principalAdicIdeal π)) {w : Cochain G ι R}
    (hz : IntegralCycle σ z) (hw : IntegralCycle σ w) (he : z ∘ gen = w ∘ gen) :
    z = w := by
  funext g
  apply principal_matrix_ext (π := π)
  intro r
  have hz' := hz.mod hi r
  have hw' := hw.mod hi r
  exact congrFun (IsMatrixCycle.ext hd hz'.cycle hw'.cycle hz'.lc hw'.lc
    (fun i => congrArg (principalAdicMk π r).mapMatrix (congrFun he i))) g

include hd in
theorem realize_cycle [IsAdicComplete (principalAdicIdeal π) R]
    (hi : IsAdic (principalAdicIdeal π)) (v : Cochain β ι R)
    (hv : ∀ r, ∃ w, CycleAt π r σ w ∧ ∀ i, w (gen i) = modCochain π r v i) :
    ∃ z : Cochain G ι R, IntegralCycle σ z ∧ z ∘ gen = v := by
  choose w hw hwgen using hv
  have compat {a r : ℕ} (h : a ≤ r) :
      (fun g => (principalAdicReduce π h).mapMatrix (w r g)) = w a := by
    have hw' := (hw r).reduce h
    apply IsMatrixCycle.ext hd hw'.cycle (hw a).cycle hw'.lc (hw a).lc
    intro i
    rw [hwgen, hwgen]
    rfl
  choose f hf using fun g i j => principal_complete (π := π) (fun r => w r g i j)
    (fun h => congrArg (fun M => M i j) (congrFun (compat h) g))
  let z : Cochain G ι R := fun g => Matrix.of (f g)
  have hz (r) : modCochain π r z = w r :=
    funext fun g => Matrix.ext fun i j => hf g i j r
  refine ⟨z, (integralCycle_iff hi).mpr ?_, ?_⟩
  · intro r
    rw [hz]
    exact hw r
  · funext i
    apply principal_matrix_ext (π := π)
    intro r
    exact (congrFun (hz r) (gen i)).trans (hwgen r i)

#print axioms realize_cycle

end NewProof.Local
