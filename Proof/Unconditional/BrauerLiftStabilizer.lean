module

public import Unconditional.BrauerConstantTrace
public import GlobalProof.Prolong

@[expose] public section


/-! For a prime induced by an embedding into the algebraic closure, the
finite stabilizer is precisely the image of the absolute decomposition group. -/
noncomputable section
namespace GlobalProof.FF.Brauer.ConstantExtension
open GroundTheory.FunctionField
open scoped Pointwise
set_option Elab.async false
set_option maxRecDepth 8300
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 118000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  {m : ℕ} [NeZero m] (M : ConstantExtension k K m E)
local notation "G" => Gal(E/K)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ν" => character k K m

def above (a : Point K) : Place k E where
  ring := a.w.comap M.j.toRingHom
  ne_top := by
    intro h
    apply a.v.property
    rw [← a.liesOver]
    apply top_unique
    intro x _
    change algebraMap K Ω x ∈ a.w
    rw [← M.j.commutes]
    exact show algebraMap K E x ∈ a.w.comap M.j.toRingHom by rw [h]; exact ValuationSubring.mem_top _
  algebraMap_mem c := by
    change M.j (algebraMap k E c) ∈ a.w
    rw [IsScalarTower.algebraMap_apply k K E,M.j.commutes]
    exact show algebraMap k K c ∈ a.w.comap (algebraMap K Ω) by
      rw [a.liesOver]; exact (intrinsicPrime k a.v).algebraMap_mem c

theorem below_above [IsFunctionField k E] [Infinite K] (a : Point K) :
    below K (M.above a) = intrinsicPrime k a.v := by
  apply Place.ext
  change (a.w.comap M.j.toRingHom).comap (algebraMap K E) = a.v.val
  rw [← a.liesOver]
  apply ValuationSubring.ext
  intro x
  change M.j (algebraMap K E x) ∈ a.w ↔ algebraMap K Ω x ∈ a.w
  rw [M.j.commutes]

theorem turn_of_decomposition (a : Point K) (t : D a) :
    turn (M.coord.symm (ν t.val)) (M.above a) = M.above a := by
  apply Place.ext
  apply ValuationSubring.ext
  intro x
  change M.j (M.coord.symm (ν t.val) x) ∈ a.w ↔ M.j x ∈ a.w
  rw [M.compat]
  have he : t.val⁻¹ • a.w = a.w :=
    MulAction.mem_stabilizer_iff.mp ((D a).inv_mem t.property)
  have h : M.j x ∈ t.val⁻¹ • a.w ↔ t.val (M.j x) ∈ a.w := by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,inv_inv]
    rfl
  rw [he] at h
  exact h.symm

theorem lift_stabilizer
    (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (a : Point K) (g : G) (hg : turn g (M.above a) = M.above a) :
    ∃ t : D a, ν t.val = M.coord g := by
  let : CompactSpace Γ := ag_compact K
  let A := {u : Γ | ν u = M.coord g}
  have hA : IsCompact A := ((character_lc k m).isClosed_fiber (M.coord g)).isCompact
  let C (x : Ω) := {u : Γ | u x ∈ a.w ↔ x ∈ a.w}
  have closed (x : Ω) : IsClosed (C x) := by
    apply isClosed_iff_frequently.mpr
    intro u hu
    obtain ⟨v,hv,eq⟩ := (hu.and_eventually ((gal_eval_lc K x).eventually_eq u)).exists
    change u x ∈ a.w ↔ x ∈ a.w
    change v x = u x at eq
    rw [← eq]
    exact hv
  by_contra no
  have empty : A ∩ ⋂ x, C x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    have eq (x : Ω) : t x ∈ a.w ↔ x ∈ a.w := Set.mem_iInter.mp ht.2 x
    apply no
    refine ⟨⟨t,MulAction.mem_stabilizer_iff.mpr ?_⟩,ht.1⟩
    apply ValuationSubring.ext
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change t.symm x ∈ a.w ↔ x ∈ a.w
    simpa only [t.apply_symm_apply] using (eq (t.symm x)).symm
  obtain ⟨s,hs⟩ := hA.elim_finite_subfamily_closed C closed empty
  obtain ⟨u,hu⟩ := character_onto k K full m (M.coord g)
  let : Algebra E Ω := M.j.toRingHom.toAlgebra
  let : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq fun x => (M.j.commutes x).symm
  let : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K:=K) E
  let : Normal E Ω := Normal.mk (fun _ => IsAlgClosed.splits _)
  have agree : a.w.comap (algebraMap E Ω) =
      (a.w.comap u.toRingHom).comap (algebraMap E Ω) := by
    apply ValuationSubring.ext
    intro x
    change M.j x ∈ a.w ↔ u (M.j x) ∈ a.w
    rw [← M.compat,hu,M.coord.symm_apply_apply]
    exact show x ∈ (M.above a).ring ↔ x ∈ (turn g (M.above a)).ring by rw [hg]
  obtain ⟨z,hz⟩ := Prolong.finite_conjugacy a.w (a.w.comap u.toRingHom) agree s
  let t : Γ := u * z.restrictScalars K
  have ht : t ∈ A := by
    apply M.coord.symm.injective
    apply AlgEquiv.ext
    intro x
    apply M.j.injective
    change M.j (M.coord.symm (ν t) x) = M.j (M.coord.symm (M.coord g) x)
    rw [M.compat,M.coord.symm_apply_apply,← show u (M.j x) = M.j (g x) by
      rw [← M.compat,hu,M.coord.symm_apply_apply]]
    exact congrArg u (z.commutes x)
  have ok : t ∈ A ∩ ⋂ x ∈ s, C x :=
    ⟨ht,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => hz x hx⟩
  rw [hs] at ok
  exact ok

#print axioms lift_stabilizer
end GlobalProof.FF.Brauer.ConstantExtension
end
