module

public import NewProof.SelmerQuotients
public import NewProof.SelmerCoordinates

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Coordinates and matrix actions on actual power quotients. -/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit.SeedRootPowerLayers

variable {R S I X G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup X] [Module R X] [Group G] {π : R} {j : ℕ}

def latticeProjection (e : X ≃ₗ[R] (I → R)) (π : R) (j : ℕ) :
    X →ₗ[R] (I → Coeff π j) :=
  LinearMap.pi (fun i => ((Ideal.span {π} : Ideal R)^j).mkQ.comp
    ((LinearMap.proj i).comp e.toLinearMap))

lemma latticeProjection_kernel (e : X ≃ₗ[R] (I → R)) (π : R) (j : ℕ) :
    powerLattice π j = (latticeProjection e π j).ker := by
  ext x
  rw [LinearMap.mem_ker,funext_iff]
  change (∃ z : X, π ^ j • z = x) ↔
    ∀ i, Ideal.Quotient.mk ((Ideal.span {π} : Ideal R)^j) (e x i) = 0
  simp only [Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩ i
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose z hz using h
    refine ⟨e.symm z,e.injective ?_⟩
    rw [map_smul,e.apply_symm_apply]
    exact funext (fun i => (hz i).symm)

def latticeEquiv (e : X ≃ₗ[R] (I → R)) (π : R) (j : ℕ) :
    PowerLayer (V := X) π j ≃ₗ[R] (I → Coeff π j) :=
  (Submodule.quotEquivOfEq _ _ (latticeProjection_kernel e π j)).trans
    ((latticeProjection e π j).quotKerEquivOfSurjective (by
      intro y
      choose z hz using fun i => Ideal.Quotient.mk_surjective (y i)
      refine ⟨e.symm z,?_⟩
      funext i
      change Ideal.Quotient.mk _ (e (e.symm z) i) = y i
      rw [e.apply_symm_apply]
      exact hz i))

lemma lattice_mk (e : X ≃ₗ[R] (I → R)) (π : R) (j : ℕ) (x : X) :
    latticeEquiv e π j (layerProjection π j x) = (algebraMap R (Coeff π j)) ∘ e x := rfl

variable [Fintype I] [DecidableEq I]

def vectorEquiv (A : GL I S) : (I → S) ≃ₗ[S] (I → S) where
  __ := A.val.mulVecLin
  invFun := A⁻¹.val.mulVecLin
  left_inv x := by
    change A⁻¹.val *ᵥ A.val *ᵥ x = x
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  right_inv x := by
    change A.val *ᵥ A⁻¹.val *ᵥ x = x
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

def vectorAction (e : X ≃ₗ[R] (I → S)) (σ : G →* GL I S) : G →* (X ≃ₗ[R] X) where
  toFun g := (e.trans ((vectorEquiv (σ g)).restrictScalars R)).trans e.symm
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change e.symm ((σ 1).val *ᵥ e x) = x
    rw [map_one,Units.val_one,one_mulVec,e.symm_apply_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change e.symm ((σ (g*h)).val *ᵥ e x) =
      e.symm ((σ g).val *ᵥ e (e.symm ((σ h).val *ᵥ e x)))
    rw [e.apply_symm_apply,mulVec_mulVec,map_mul,Units.val_mul]

lemma vector_apply (e : X ≃ₗ[R] (I → S)) (σ : G →* GL I S) (g : G) (x : X) :
    e (vectorAction e σ g x) = (σ g).val *ᵥ e x := e.apply_symm_apply _

omit [Algebra R S] in
lemma map_vector (f : R →+* S) (A : GL I R) (x : I → R) :
    f ∘ (A.val *ᵥ x) = (GeneralLinearGroup.map f A).val *ᵥ (f ∘ x) := by
  funext i
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum,map_mul,GeneralLinearGroup.map_apply]

/-- Every comparison can be checked on one representative in the
integral compact group, using the same integral linear map at all levels. -/
lemma matrix_layer (e : X ≃ₗ[R] (I → R)) (σ : G →* GL I (Coeff π j)) (g : G)
    (A : GL I R) (agree : σ g = GeneralLinearGroup.map (algebraMap R (Coeff π j)) A)
    (x : X) :
    vectorAction (latticeEquiv e π j) σ g (layerProjection π j x) =
      layerProjection π j (e.symm (A.val *ᵥ e x)) := by
  apply (latticeEquiv e π j).injective
  rw [vector_apply,lattice_mk,lattice_mk,e.apply_symm_apply,map_vector,agree]

#print axioms latticeEquiv
#print axioms vectorAction
#print axioms matrix_layer
end NewProof.Selmer
