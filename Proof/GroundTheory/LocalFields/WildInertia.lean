module

public import Mathlib
public import GroundTheory.LocalFields.TameExtension
public import GroundTheory.ProfiniteCohomology.IsProPGroupSubgroupIffIsPGroupMap
public import GroundTheory.ProfiniteCohomology.NotDvdSuperIndexIffMap
public import GroundTheory.ProfiniteCohomology.GaloisModules.FixedField

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

set_option maxSynthPendingDepth 1

noncomputable section

open IntermediateField ValuativeRel InfiniteGalois GroundTheory.ProfCoh

namespace GroundTheory.LocalField

section Definition

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω]

def inertiaGroup : Subgroup (Ω ≃ₐ[K] Ω) := (maximalUnramifiedExtension K Ω).fixingSubgroup

def wildInertiaGroup : Subgroup (Ω ≃ₐ[K] Ω) := (tameExtension K Ω).fixingSubgroup

end Definition

section GroupTheory

variable {G : Type*} [Group G]

end GroupTheory

section Galois

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]

end Galois

section Valued

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]

variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  [IsSepClosed Ω]

end Valued

section SeparableClosure

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

instance normal_inertiaGroup : (inertiaGroup K Ω).Normal :=
  IsGalois.fixingSubgroup_normal_of_isGalois _

instance normal_wildInertiaGroup : (wildInertiaGroup K Ω).Normal :=
  IsGalois.fixingSubgroup_normal_of_isGalois _

end SeparableClosure

end GroundTheory.LocalField
