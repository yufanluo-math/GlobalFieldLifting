module

public import NewProof.FramedOrder
public import WittPrimeAdicCompact433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The finite free local coefficient map and compact topology
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing LiftingAudit LiftingCharZero.PadicFixedDeterminant

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
    (S : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Finite (ResidueField S)] [CharP (ResidueField S) p]

local notation "D" => ResidueField S
local notation "W" => WittVector p k
local notation "V" => WittVector p (ResidueField S)

theorem finite_free_map [Algebra V S] [Module.Finite V S]
    (hinj : Function.Injective (algebraMap V S))
    (hr : (residue S).comp (algebraMap V S) = WittVector.constantCoeff)
    (i : k →+* D) :
    ∃ _ : Algebra W S, Module.Finite W S ∧ Module.Free W S ∧
      IsLocalHom (algebraMap W S) ∧
      (residue S).comp (algebraMap W S) = i.comp WittVector.constantCoeff := by
  let : Algebra W V := (WittVector.map i).toAlgebra
  let f := (algebraMap V S).comp (WittVector.map i)
  let : Algebra W S := f.toAlgebra
  let : IsScalarTower W V S := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite W V := finiteWittResidueExtension p i
  let : Module.Finite W S := Module.Finite.trans V S
  have hj : Function.Injective (algebraMap W S) :=
    hinj.comp (WittVector.map_injective i i.injective)
  let : Module.IsTorsionFree W S := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  have hint : (algebraMap W S).IsIntegral := fun x => IsIntegral.of_finite _ x
  refine ⟨f.toAlgebra,inferInstance,Module.free_of_finite_type_torsion_free',
    hint.isLocalHom hj,?_⟩
  apply RingHom.ext
  intro x
  exact DFunLike.congr_fun hr (WittVector.map i x)

theorem local_continuous {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]
    (f : A →+* B) [IsLocalHom f] (ha : IsAdic (maximalIdeal A)) (hb : IsAdic (maximalIdeal B)) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f.toAddMonoidHom
  change ContinuousAt f 0
  rw [ContinuousAt,map_zero,ha.hasBasis_nhds_zero.tendsto_iff hb.hasBasis_nhds_zero]
  intro n _
  refine ⟨n,trivial,?_⟩
  intro x hx
  have hm : (maximalIdeal A ^ n).map f ≤ maximalIdeal B ^ n := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (map_maximalIdeal_le f) n
  exact hm (Ideal.mem_map_of_mem f hx)

theorem compact_coefficient [IsAdicComplete (maximalIdeal S) S] :
    ∃ (_ : UniformSpace S) (_ : IsUniformAddGroup S) (_ : IsTopologicalRing S)
      (_ : CompactSpace S) (_ : T2Space S), IsAdic (maximalIdeal S) := by
  let : WithIdeal S := ⟨maximalIdeal S⟩
  let : UniformSpace S := WithIdeal.instUniformSpace S
  have had : IsAdic (maximalIdeal S) := rfl
  let : CompactSpace S := compactSpace_of_complete_adic_finite_quotients433 _ had
    fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  let : T2Space S := (had.isAdicComplete_iff.mp inferInstance).2
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,had⟩

#print axioms finite_free_map
#print axioms compact_coefficient
end NewProof.Framed
