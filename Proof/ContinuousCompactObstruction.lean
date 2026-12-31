module

public import ContinuousRingLowDegree

@[expose] public section


/-!
Actual positive-degree compact cochains for a family of local groups,
and the quotient by literal allowed local cocycles. The group maps,
cochains, differentials, cocycle kernels, boundaries and obstruction
quotient are all constructed. In particular the zero-class criterion is
proved from a quotient, not postulated as a lifting theorem.

Only degrees relevant to H2 are needed here. No global arithmetic
duality, Selmer vanishing, coefficient exactness, or existence of seeds
is assumed or proved in this file.
-/
noncomputable section
namespace ContinuousCompactObstruction
open ContinuousRingLowDegree
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false

variable (R G M J : Type*) [CommRing R] [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G]
variable [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
variable (U : J → Type*) [∀ v,Group (U v)] [∀ v,TopologicalSpace (U v)]
variable [∀ v,IsTopologicalGroup (U v)]
variable (lambda : ∀ v,U v →* G) (hlambda : ∀ v,Continuous (lambda v))
variable (rho : G →* (M ≃ₗ[R] M))
variable (hact : Continuous (fun p : G×M => rho p.1 p.2))

local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R M := ⟨fun _ => continuous_of_discreteTopology⟩

def localAction (v : J) : U v →* (M ≃ₗ[R] M) := rho.comp (lambda v)

include hact hlambda in
theorem continuous_localAction (v : J) :
    Continuous (fun p : U v×M => localAction R G M J U lambda rho v p.1 p.2) :=
  hact.comp (((hlambda v).comp continuous_fst).prodMk continuous_snd)

def restrictOne (v : J) : C1 G M →ₗ[R] C1 (U v) M where
  toFun f := ⟨fun u => f (lambda v u),f.continuous.comp (hlambda v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictTwo (v : J) : C2 G M →ₗ[R] C2 (U v) M where
  toFun c := ⟨fun p => c (lambda v p.1,lambda v p.2),c.continuous.comp
    (((hlambda v).comp continuous_fst).prodMk ((hlambda v).comp continuous_snd))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_dOne (v : J) (f : C1 G M) :
    restrictTwo R G M J U lambda hlambda v (dOne R G M rho hact f)=
    dOne R (U v) M (localAction R G M J U lambda rho v)
      (continuous_localAction R G M J U lambda hlambda rho hact v)
      (restrictOne R G M J U lambda hlambda v f) := by
  ext p
  change rho (lambda v p.1) (f (lambda v p.2))-
    f (lambda v p.1*lambda v p.2)+f (lambda v p.1)=
      rho (lambda v p.1) (f (lambda v p.2))-
        f (lambda v (p.1*p.2))+f (lambda v p.1)
  rw [(lambda v).map_mul]

abbrev CompactOne := C1 G M × (J → M)
abbrev CompactTwo := C2 G M × (∀ v,C1 (U v) M)
abbrev CompactThree := C3 G M × (∀ v,C2 (U v) M)

def differentialOne : CompactOne G M J →ₗ[R] CompactTwo G M J U where
  toFun x := (dOne R G M rho hact x.1,fun v =>
    -(restrictOne R G M J U lambda hlambda v x.1)-
    dZero R (U v) M (localAction R G M J U lambda rho v)
      (continuous_localAction R G M J U lambda hlambda rho hact v) (x.2 v))
  map_add' x y := by
    apply Prod.ext
    · exact map_add _ _ _
    · funext v
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,neg_add_rev]
      abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul _ _ _
    · funext v
      change -(restrictOne R G M J U lambda hlambda v (a • x.1))-
        dZero R (U v) M (localAction R G M J U lambda rho v)
          (continuous_localAction R G M J U lambda hlambda rho hact v) (a • x.2 v)=
        a • (-(restrictOne R G M J U lambda hlambda v x.1)-
          dZero R (U v) M (localAction R G M J U lambda rho v)
            (continuous_localAction R G M J U lambda hlambda rho hact v) (x.2 v))
      simp only [map_smul,smul_sub,smul_neg]

def differentialTwo : CompactTwo G M J U →ₗ[R] CompactThree G M J U where
  toFun x := (dTwo R G M rho hact x.1,fun v =>
    restrictTwo R G M J U lambda hlambda v x.1+
      dOne R (U v) M (localAction R G M J U lambda rho v)
        (continuous_localAction R G M J U lambda hlambda rho hact v) (x.2 v))
  map_add' x y := by
    apply Prod.ext
    · exact map_add _ _ _
    · funext v
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
      abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul _ _ _
    · funext v
      change restrictTwo R G M J U lambda hlambda v (a • x.1)+
        dOne R (U v) M (localAction R G M J U lambda rho v)
          (continuous_localAction R G M J U lambda hlambda rho hact v) (a • x.2 v)=
        a • (restrictTwo R G M J U lambda hlambda v x.1+
          dOne R (U v) M (localAction R G M J U lambda rho v)
            (continuous_localAction R G M J U lambda hlambda rho hact v) (x.2 v))
      simp only [map_smul,smul_add]

theorem differentialTwo_comp_one :
    (differentialTwo R G M J U lambda hlambda rho hact).comp
      (differentialOne R G M J U lambda hlambda rho hact)=0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact LinearMap.congr_fun (dTwo_comp_dOne R G M rho hact) x.1
  · funext v
    change restrictTwo R G M J U lambda hlambda v (dOne R G M rho hact x.1)+
      dOne R (U v) M (localAction R G M J U lambda rho v)
        (continuous_localAction R G M J U lambda hlambda rho hact v)
        (-(restrictOne R G M J U lambda hlambda v x.1)-
          dZero R (U v) M (localAction R G M J U lambda rho v)
            (continuous_localAction R G M J U lambda hlambda rho hact v) (x.2 v))=0
    rw [map_sub,map_neg,restrict_dOne]
    have hz := LinearMap.congr_fun
      (dOne_comp_dZero R (U v) M (localAction R G M J U lambda rho v)
        (continuous_localAction R G M J U lambda hlambda rho hact v)) (x.2 v)
    change dOne R (U v) M (localAction R G M J U lambda rho v)
      (continuous_localAction R G M J U lambda hlambda rho hact v)
      (dZero R (U v) M (localAction R G M J U lambda rho v)
        (continuous_localAction R G M J U lambda hlambda rho hact v) (x.2 v))=0 at hz
    rw [hz]
    abel

abbrev CompactZ2 := LinearMap.ker (differentialTwo R G M J U lambda hlambda rho hact)

def boundary : CompactOne G M J →ₗ[R] CompactZ2 R G M J U lambda hlambda rho hact :=
  (differentialOne R G M J U lambda hlambda rho hact).codRestrict _
    (fun x => LinearMap.congr_fun
      (differentialTwo_comp_one R G M J U lambda hlambda rho hact) x)

variable (Z : ∀ v,Submodule R
  (Z1 R (U v) M (localAction R G M J U lambda rho v)
    (continuous_localAction R G M J U lambda hlambda rho hact v)))

def allowed : (∀ v,Z v) →ₗ[R] CompactZ2 R G M J U lambda hlambda rho hact where
  toFun z := ⟨(0,fun v => (z v).val.val),by
    apply Prod.ext
    · exact map_zero _
    · funext v
      change restrictTwo R G M J U lambda hlambda v 0+
        dOne R (U v) M _ _ (z v).val.val=0
      rw [map_zero,zero_add]
      exact (z v).val.property⟩
  map_add' z w := by
    apply Subtype.ext
    apply Prod.ext
    · exact (zero_add _).symm
    · rfl
  map_smul' a z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (smul_zero a).symm
    · rfl

abbrev Obstruction := CompactZ2 R G M J U lambda hlambda rho hact ⧸
  (LinearMap.range (boundary R G M J U lambda hlambda rho hact) ⊔
    LinearMap.range (allowed R G M J U lambda hlambda rho hact Z))

theorem obstruction_zero_iff (c : CompactZ2 R G M J U lambda hlambda rho hact) :
    (Submodule.Quotient.mk c : Obstruction R G M J U lambda hlambda rho hact Z)=0 ↔
    ∃ f : C1 G M, ∃ t : J → M, ∃ z : ∀ v,Z v,
      c.val.1=dOne R G M rho hact f ∧
      ∀ v,c.val.2 v= -(restrictOne R G M J U lambda hlambda v f)-
        dZero R (U v) M (localAction R G M J U lambda rho v)
          (continuous_localAction R G M J U lambda hlambda rho hact v) (t v)+
        (z v).val.val := by
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_sup]
  constructor
  · rintro ⟨a,⟨⟨f,t⟩,rfl⟩,b,⟨z,rfl⟩,he⟩
    refine ⟨f,t,z,?_,?_⟩
    · apply ContinuousMap.ext
      intro p
      simpa [boundary,differentialOne,allowed] using
        (congrArg (fun x => x.val.1 p) he).symm
    · intro v
      apply ContinuousMap.ext
      intro u
      simpa [boundary,differentialOne,allowed] using (congrArg (fun x => x.val.2 v u) he).symm
  · rintro ⟨f,t,z,hf,ht⟩
    refine ⟨boundary R G M J U lambda hlambda rho hact (f,t),⟨(f,t),rfl⟩,
      allowed R G M J U lambda hlambda rho hact Z z,⟨z,rfl⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousMap.ext
      intro p
      simpa [boundary,differentialOne,allowed] using
        (congrArg (fun f : C2 G M => f p) hf).symm
    · funext v
      apply ContinuousMap.ext
      intro u
      simpa [boundary,differentialOne,allowed] using
        (congrArg (fun f : C1 (U v) M => f u) (ht v)).symm

#print axioms restrict_dOne
#print axioms differentialTwo_comp_one
#print axioms boundary
#print axioms allowed
#print axioms obstruction_zero_iff
end ContinuousCompactObstruction
