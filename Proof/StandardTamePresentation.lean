module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic

@[expose] public section


/-! EXTERNAL STANDARD INPUT: the profinite tame presentation of the
local Galois quotient. References and normalization are registered in
standard_arithmetic_inputs.txt. The input is explicitly parameterized,
not asserted as a new Lean axiom or proved by this file.

For residue cardinality Q, arithmetic Frobenius phi and a compatible
tame inertia generator tau have the sole profinite relation
phi*tau*phi^-1=tau^Q. The universal property below is exactly the
meaning of that standard profinite presentation. It is independent of
the manuscript's rings, matrices, cocycle lattices and global claims. -/
noncomputable section
namespace StandardTamePresentation
universe u v
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Presentation (Q : ℕ) where
  phi : G
  tau : G
  generators : (Subgroup.closure ({phi,tau} : Set G)).topologicalClosure=⊤
  tame_relation : phi*tau*phi⁻¹=tau^Q
  universal : ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] (X Y : H),
    X*Y*X⁻¹=Y^Q → ∃ rho : G →* H, Continuous rho ∧ rho phi=X ∧ rho tau=Y

variable {G}
namespace Presentation
variable {Q : ℕ} (t : Presentation.{u,v} G Q)
variable (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
variable (X Y : H) (hrel : X*Y*X⁻¹=Y^Q)

def realize : G →* H := Classical.choose (t.universal H X Y hrel)

theorem realize_continuous : Continuous (t.realize H X Y hrel) :=
  (Classical.choose_spec (t.universal H X Y hrel)).1
theorem realize_phi : t.realize H X Y hrel t.phi=X :=
  (Classical.choose_spec (t.universal H X Y hrel)).2.1
theorem realize_tau : t.realize H X Y hrel t.tau=Y :=
  (Classical.choose_spec (t.universal H X Y hrel)).2.2

omit [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem hom_unique (f k : G →* H) (hf : Continuous f) (hk : Continuous k)
    (hphi : f t.phi=k t.phi) (htau : f t.tau=k t.tau) : f=k := by
  let Z : Subgroup G :=
    { carrier := {g | f g=k g}
      one_mem' := by simp
      mul_mem' := by intro g h hg hh; change f (g*h)=k (g*h); rw [map_mul,map_mul,hg,hh]
      inv_mem' := by intro g hg; change f g⁻¹=k g⁻¹; rw [map_inv,map_inv,hg] }
  have hle : Subgroup.closure ({t.phi,t.tau} : Set G)≤Z := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases hg with rfl | hg
    · exact hphi
    · exact (Set.mem_singleton_iff.mp hg) ▸ htau
  have hc : IsClosed (Z : Set G) := isClosed_eq hf hk
  have hall : (⊤ : Subgroup G)≤Z := by
    rw [←t.generators]
    exact Subgroup.topologicalClosure_minimal _ hle hc
  apply MonoidHom.ext
  intro g
  exact hall (Subgroup.mem_top g)

#print axioms realize
#print axioms realize_continuous
#print axioms realize_phi
#print axioms hom_unique
end Presentation
end StandardTamePresentation
