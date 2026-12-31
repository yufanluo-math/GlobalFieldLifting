module

public import FiniteCosetInduction
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace W]

/-- The actual quotient of a topological group by an open subgroup
has discrete left cosets. -/
theorem discrete_actual_left_cosets
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : DiscreteTopology (G ⧸ H) := by
  apply discreteTopology_iff_singleton_mem_nhds.mpr
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  let U : Set G := (fun g : G => a⁻¹*g) ⁻¹' (H : Set G)
  have hU : IsOpen U := hH.preimage (continuous_const.mul continuous_id)
  have him : (QuotientGroup.mk : G → G ⧸ H) '' U = {QuotientGroup.mk a} := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact Set.mem_singleton_iff.mpr ((QuotientGroup.eq.mpr hb).symm)
    · intro hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      refine ⟨a, ?_, rfl⟩
      change a⁻¹*a ∈ H
      rw [inv_mul_cancel]
      exact H.one_mem
  have hopen := (QuotientGroup.isOpenMap_coe (N := H)) U hU
  change IsOpen ((QuotientGroup.mk : G → G ⧸ H) '' U) at hopen
  rw [him] at hopen
  exact hopen.mem_nhds rfl

/-- The vector orbit map of the actual induced action is continuous
for any open finite-index stabilizer and continuous stabilizer action.
The result uses the quotient topology of the literal left cosets. -/
theorem continuous_induced_vector_orbit
    (H : Subgroup G) (hH : IsOpen (H : Set G))
    (ρ : H →* (W ≃ₗ[k] W))
    (hρ : Continuous (fun a : H × W => ρ a.1 a.2))
    (x : (G ⧸ H) → W) :
    Continuous (fun g => induceInCosetFrame (actualInductionCosetFrame H) ρ g x) := by
  letI : DiscreteTopology (G ⧸ H) := discrete_actual_left_cosets H hH
  let frame := actualInductionCosetFrame H
  have cRep : Continuous frame.representatives := continuous_of_discreteTopology
  have cX : Continuous x := continuous_of_discreteTopology
  apply continuous_pi
  intro j
  let pos (g : G) : G ⧸ H := (frame.perm g)⁻¹ j
  have cPos : Continuous pos := (continuous_inv.smul continuous_const)
  let block (g : G) : H := inductionCosetBlock frame g (pos g)
  have cRaw : Continuous (fun g : G => (frame.representatives j)⁻¹*(g*frame.representatives (pos g))) :=
    continuous_const.mul (continuous_id.mul (cRep.comp cPos))
  have eq (g : G) : (frame.representatives j)⁻¹*(g*frame.representatives (pos g)) = (block g).val := by
    change (frame.representatives j)⁻¹*(g*frame.representatives (pos g)) =
      (frame.representatives (frame.perm g (pos g)))⁻¹*(g*frame.representatives (pos g))
    rw [show frame.perm g (pos g) = j from (frame.perm g).apply_symm_apply j]
  have cVal : Continuous (fun g => (block g).val) := cRaw.congr eq
  have cBlock : Continuous block := Topology.IsInducing.subtypeVal.continuous_iff.mpr cVal
  change Continuous (fun g => ρ (block g) (x (pos g)))
  exact hρ.comp (cBlock.prodMk (cX.comp cPos))

#print axioms discrete_actual_left_cosets
#print axioms continuous_induced_vector_orbit

end LiftingCharZero.CHT
