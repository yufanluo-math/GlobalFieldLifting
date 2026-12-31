module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalGenerators
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A cocycle on an arbitrary profinite quotient is determined on any
dense generating set. This also works over each literal coefficient
quotient, with locally constant cochains and changing actions upstairs. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit Filter Topology

variable {R G ι β : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι]

def IsMatrixCycle (σ : G →* GL ι R) (z : Cochain G ι R) : Prop :=
  ∀ g h, z (g*h) = z g + (σ g).val * z h * (σ g)⁻¹.val

omit [Group G] in
theorem isClosed_eq_of_lc {α : Type} {f f' : G → α} (hf : IsLocallyConstant f)
    (hf' : IsLocallyConstant f') : IsClosed {x | f x = f' x} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [hf.eventually_eq x, hf'.eventually_eq x] with y hy hy'
  exact fun h => hx (hy.symm.trans (h.trans hy'))

section Dense

variable [IsTopologicalGroup G] {gen : β → G}
  (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)

include hd in
theorem dense_monoid_ext {H : Type} [Monoid H] {σ τ : G →* H}
    (hs : IsLocallyConstant (σ : G → H)) (ht : IsLocallyConstant (τ : G → H))
    (he : ∀ i, σ (gen i) = τ (gen i)) : σ = τ := by
  have hle : Subgroup.closure (Set.range gen) ≤ σ.eqLocus τ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact he i
  have htop := Subgroup.topologicalClosure_minimal _ hle (isClosed_eq_of_lc hs ht)
  rw [hd] at htop
  exact MonoidHom.ext fun g => htop (Subgroup.mem_top g)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem IsMatrixCycle.one {σ : G →* GL ι R} {z : Cochain G ι R}
    (hz : IsMatrixCycle σ z) : z 1 = 0 := by
  have h := hz 1 1
  rw [map_one, inv_one, one_mul] at h
  change z 1 = z 1 + (1 : Matrix ι ι R) * z 1 * 1 at h
  rw [one_mul, mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include hd in
theorem IsMatrixCycle.ext {σ : G →* GL ι R} {z w : Cochain G ι R}
    (hz : IsMatrixCycle σ z) (hw : IsMatrixCycle σ w) (hzc : IsLocallyConstant z)
    (hwc : IsLocallyConstant w) (he : ∀ i, z (gen i) = w (gen i)) : z = w := by
  let K : Subgroup G := {
    carrier := {g | z g = w g}
    one_mem' := hz.one.trans hw.one.symm
    mul_mem' := by
      intro x y hx hy
      change z x = w x at hx
      change z y = w y at hy
      change z (x*y) = w (x*y)
      rw [hz, hw, hx, hy]
    inv_mem' := by
      intro g h
      change z g = w g at h
      have heq := (hz g⁻¹ g).symm.trans (by
        rw [inv_mul_cancel, hz.one, ← hw.one, ← inv_mul_cancel g, hw])
      rw [h] at heq
      exact add_right_cancel heq }
  have hle : Subgroup.closure (Set.range gen) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact he i
  have htop := Subgroup.topologicalClosure_minimal _ hle (isClosed_eq_of_lc hzc hwc)
  rw [hd] at htop
  exact funext fun g => htop (Subgroup.mem_top g)

end Dense

omit [TopologicalSpace G] in
theorem IsMatrixCycle.map {σ : G →* GL ι R} {z : Cochain G ι R}
    (hz : IsMatrixCycle σ z) {S : Type} [CommRing S] (f : R →+* S) :
    IsMatrixCycle ((GeneralLinearGroup.map f).comp σ) (fun g => f.mapMatrix (z g)) := by
  intro g h
  dsimp only
  rw [hz, map_add, map_mul, map_mul, MonoidHom.comp_apply, ← map_inv (GeneralLinearGroup.map f)]
  rfl

theorem map_trace {S : Type} [CommRing S] (f : R →+* S) (X : Matrix ι ι R) :
    f X.trace = (f.mapMatrix X).trace :=
  map_sum f (fun i => X i i) Finset.univ

abbrev modRep (π : R) (r : ℕ) (σ : G →* GL ι R) :=
  (GeneralLinearGroup.map (principalAdicMk π r)).comp σ

structure CycleAt (π : R) (r : ℕ) (σ : G →* GL ι R)
    (z : Cochain G ι (PrincipalAdicQuotient π r)) : Prop where
  lc : IsLocallyConstant z
  tr : ∀ g, (z g).trace = 0
  cycle : IsMatrixCycle (modRep π r σ) z

theorem CycleAt.reduce {π : R} {a r : ℕ} (har : a ≤ r) {σ : G →* GL ι R}
    {z : Cochain G ι (PrincipalAdicQuotient π r)} (hz : CycleAt π r σ z) :
    CycleAt π a σ (fun g => (principalAdicReduce π har).mapMatrix (z g)) where
  lc := hz.lc.comp _
  tr g := by rw [← map_trace, hz.tr, map_zero]
  cycle := hz.cycle.map (principalAdicReduce π har)

variable [TopologicalSpace R] {π : R}

omit [Group G] in
theorem lc_modCochain (hi : IsAdic (principalAdicIdeal π)) (a : ℕ)
    {z : Cochain G ι R} (hz : Continuous z) : IsLocallyConstant (modCochain π a z) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have he : ∀ᶠ x in 𝓝 g, ∀ i j, principalAdicMk π a (z x i j) = principalAdicMk π a (z g i j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ht := (hi.hasBasis_nhds (z g i j)).tendsto_right_iff.mp
      ((hz.matrix_elem i j).continuousAt (x := g)) a trivial
    filter_upwards [ht] with x hx
    obtain ⟨y, hy, he⟩ := hx
    apply Ideal.Quotient.eq.mpr
    change z g i j + y = z x i j at he
    rwa [← he, add_sub_cancel_left]
  exact he.mono fun x hx => Matrix.ext (hx · ·)

omit [Group G] in
theorem continuous_of_lc_modCochain (hi : IsAdic (principalAdicIdeal π))
    {z : Cochain G ι R} (hz : ∀ a, IsLocallyConstant (modCochain π a z)) :
    Continuous z := by
  apply continuous_matrix
  intro i j
  rw [continuous_iff_continuousAt]
  intro g
  apply ((hi.hasBasis_nhds (z g i j)).tendsto_right_iff).mpr
  intro a _
  filter_upwards [(hz a).eventually_eq g] with x hx
  have he : principalAdicMk π a (z x i j) = principalAdicMk π a (z g i j) :=
    congrArg (fun M => M i j) hx
  exact ⟨_, Ideal.Quotient.eq.mp he, (add_comm _ _).trans (sub_add_cancel _ _)⟩

theorem lc_modRep (hi : IsAdic (principalAdicIdeal π)) (a : ℕ)
    {σ : G →* GL ι R} (hs : Continuous σ) :
    IsLocallyConstant (modRep π a σ : G → GL ι (PrincipalAdicQuotient π a)) := by
  have hv := lc_modCochain hi a (Units.continuous_val.comp hs)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [hv.eventually_eq g] with x hx
  exact Units.ext hx

theorem modRep_ext [IsTopologicalGroup G] (hi : IsAdic (principalAdicIdeal π)) (a : ℕ)
    {gen : β → G} (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)
    {σ τ : G →* GL ι R} (hs : Continuous σ) (ht : Continuous τ)
    (he : ∀ i, modRep π a σ (gen i) = modRep π a τ (gen i)) :
    modRep π a σ = modRep π a τ :=
  dense_monoid_ext hd (lc_modRep hi a hs) (lc_modRep hi a ht) he

#print axioms IsMatrixCycle.ext
#print axioms modRep_ext

end NewProof.Local
