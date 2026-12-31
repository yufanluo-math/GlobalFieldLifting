module

public import NewProof.Sites
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! From Chebotarev for a single finite image to simultaneous readings of
any finite list of locally constant functions. The values are taken at
one element of G, so intersections of the cutout fields are respected. -/
namespace NewProof
variable {G P B : Type} [Group G] [TopologicalSpace G] {X : Sites G P B}

def Chebotarev (X : Sites G P B) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (f : G →* H), IsLocallyConstant (f : G → H) →
    ∀ (g : G) (avoid : Finset P), ∃ r : B, X.prime r ∉ avoid ∧
      (∀ t ∈ X.inertia r, f t = 1) ∧ f (X.φ r) = f g

theorem lc_tuple {Y I : Type*} [TopologicalSpace Y] [Finite I] {Z : I → Type*}
    (f : ∀ i, Y → Z i) (h : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun y i => f i y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [Filter.eventually_all.mpr (fun i => (h i).eventually_eq y)] with z hz
  exact funext hz

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem Chebotarev.read (cheb : Chebotarev X) {Z : Type*} {f : G → Z}
    (h : IsLocallyConstant f) (g : G) (avoid : Finset P) :
    ∃ r : B, X.prime r ∉ avoid ∧ f (X.φ r) = f g := by
  let W := {x : G | f (g*x) = f g}
  have ho : IsClopen W :=
    (h.comp_continuous (continuous_const.mul continuous_id : Continuous (fun x => g*x))).isClopen_fiber _
  have h1 : (1 : G) ∈ W := by change f (g*1) = _; rw [mul_one]
  obtain ⟨U,hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ho h1
  let N := (U : Subgroup G)
  let : N.Normal := U.isNormal'
  let : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen _ U.toOpenSubgroup.isOpen
  let : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  let π := QuotientGroup.mk' N
  have hl : IsLocallyConstant (π : G → G ⧸ N) :=
    (IsLocallyConstant.of_discrete (id : G ⧸ N → G ⧸ N)).comp_continuous
      (QuotientGroup.continuous_mk (N := N))
  obtain ⟨r,hr,_,eq⟩ := cheb _ π hl g avoid
  have hu : g⁻¹ * X.φ r ∈ N := (QuotientGroup.eq (s := N)).mp eq.symm
  have e : f (g * (g⁻¹ * X.φ r)) = f g := hU hu
  rw [mul_inv_cancel_left] at e
  exact ⟨r,hr,e⟩

#print axioms Chebotarev.read
end NewProof
