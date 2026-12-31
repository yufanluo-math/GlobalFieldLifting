module

public import NewProof.LocalOrbitCoordinates
public import ActualTensorMultiplicityEvaluation
public import ConstituentMultiplicityQuotientEquiv
public import OriginalOrbitComponentTensorLift

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
Isolated algebraic orbit calculations used in §4.1, adapted from the
earlier Lean sources below. Local section hashes refer to the original
files before namespace/import adjustments. No arithmetic input or
arithmetic application from these sources is imported here.
 - MainNumberFiveSecondTameFrames433.lean sha256 1bc1b041655e15b134dd3591b07c298ad89e7d83b51dd85220bd42571e039d89
-/
open LiftingCharZero LiftingCharZero.CHT LiftingCharZero.TameJordan TameJordanCentralizerDet

/- MainNumberFiveSecondTameFrames433.lean, lines 695–1080 -/
/- Source port-4331/sources/ActualConstituentHomEvaluation.lean  sha256 733cd051937062c1e3ae902ef82b638c56e131731a0b7a395cada12a03c93cd5 -/
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 380000

namespace NewProof.Local.Orbit

open scoped TensorProduct

variable {k G V I : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable [Module.Finite k V] [Fintype I]
variable (P : Subgroup G) (ρ : G →* (V ≃ₗ[k] V))
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "A" => MonoidAlgebra k P
local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- For the original Maschke type block, the literal tensor evaluation
is an isomorphism. The inertia-equivariant frame is constructed from
the original family. The scalar endomorphism condition is the one
obtained after splitting the residue field. -/
theorem actualConstituentHomEvaluation
    (hS : ∀ a : I, IsSimpleModule A (M a)) (hi : iSupIndep M) (a : I) :
    let S := constituentTypeSummand M (cl a)
    let W := actualInertiaSubmodule P ρ (M a)
    let U := actualInertiaSubmodule P ρ S
    let τ := actualInertiaSubmoduleAction P ρ (M a)
    let σ := actualInertiaSubmoduleAction P ρ S
    (∀ F : Module.End k W, (∀ p x, F (τ p x) = τ p (F x)) → ∃ c : k, F = c • LinearMap.id) →
    ∃ E : W ⊗[k] constituentMultiplicity τ σ ≃ₗ[k] U,
      E.toLinearMap = constituentTensorEvaluation τ σ := by
  classical
  intro S W U τ σ schur
  have hM : M a ≠ ⊥ := (isSimpleModule_iff_isAtom.mp (hS a)).1
  have hW : W ≠ ⊥ := by
    intro h
    apply hM
    apply actualInertiaSubmodule_injective P ρ
    change W = actualInertiaSubmodule P ρ ⊥
    rw [h]
    unfold actualInertiaSubmodule
    simp
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  obtain ⟨e, he⟩ := actualConstituentIsotypicFrame P ρ M hi a
  exact actual_tensor_multiplicity_evaluation_equiv τ σ e he schur


end NewProof.Local.Orbit
end

/- Source port-4331/sources/OriginalStabilizerBlockAction.lean  sha256 46d165b2925d7ac494fc61d779a852fac1c340b4f09581be451321cab201af12 -/
noncomputable section

namespace NewProof.Local.Orbit

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : G →* (V ≃ₗ[k] V)) (U : Submodule k V) (H : Subgroup G)
variable (hH : H ≤ residualSubmoduleStabilizer ρ U)

/-- The original stabilizer acts on the original invariant block, via
restriction of each literal operator. -/
def originalStabilizerBlockAction : H →* (U ≃ₗ[k] U) :=
  stableResidualSubmoduleAction (ρ.comp H.subtype) U (by
    intro g
    rintro _ ⟨v, hv, rfl⟩
    exact ((hH g.property) v).mp hv)

theorem originalStabilizerBlockAction_apply (g : H) (v : U) :
    (originalStabilizerBlockAction ρ U H hH g v).val = ρ g.val v.val := rfl

variable [TopologicalSpace G] [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable [TopologicalSpace (U ≃ₗ[k] U)] [DiscreteTopology (U ≃ₗ[k] U)]

/-- The restricted residual action is continuous in its discrete
topology, for the actual subgroup topology on the stabilizer. -/
theorem originalStabilizerBlockAction_continuous (cρ : Continuous ρ) :
    Continuous (originalStabilizerBlockAction ρ U H hH) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have h := (cρ.comp (continuous_subtype_val (p := (· ∈ H)))).continuousAt (x := g)
  rw [ContinuousAt, nhds_discrete (V ≃ₗ[k] V), Filter.tendsto_pure] at h
  rw [ContinuousAt, nhds_discrete (U ≃ₗ[k] U), Filter.tendsto_pure]
  filter_upwards [h] with g' hg
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [originalStabilizerBlockAction_apply, originalStabilizerBlockAction_apply]
  exact DFunLike.congr_fun hg x.val


end NewProof.Local.Orbit
end

/- Source port-4331/sources/StabilizerMultiplicityQuotient.lean  sha256 9d5f23c79f34e816b5ba02da26fa211a3bea70a6dacba91f980e3bd6cf54e403 -/
noncomputable section
set_option maxHeartbeats 3100000

namespace NewProof.Local.Orbit

open scoped TensorProduct

variable {k G W V : Type*} [Field k] [Group G]
variable [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
variable (P H : Subgroup G) [P.Normal] (hPH : P ≤ H)
variable (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V))

local notation "M" => constituentMultiplicity τ ρ
local notation "ι" => Subgroup.inclusion hPH
local notation "N" => P.comap H.subtype

variable [TopologicalSpace G]
variable [TopologicalSpace (W ≃ₗ[k] W)] [DiscreteTopology (W ≃ₗ[k] W)]
variable [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable [TopologicalSpace ((constituentMultiplicity τ ρ) ≃ₗ[k] (constituentMultiplicity τ ρ))]
variable [DiscreteTopology ((constituentMultiplicity τ ρ) ≃ₗ[k] (constituentMultiplicity τ ρ))]

/-- For the literal stabilizer subgroup, restrictions of the two
representations to the original P determine a continuous
multiplicity action through the actual quotient by the comap of P. -/
theorem stabilizerMultiplicityQuotient
    (A : H →* (W ≃ₗ[k] W)) (B : H →* (V ≃ₗ[k] V))
    (hA : A.comp ι = τ) (hB : B.comp ι = ρ) (cA : Continuous A) (cB : Continuous B) :
    ∃ μ : H ⧸ N →* (M ≃ₗ[k] M), Continuous μ ∧
      (∀ g f w, (μ (QuotientGroup.mk' N g) f).val w = B g (f.val ((A g)⁻¹ w))) ∧
      ∀ g, (constituentTensorEvaluation τ ρ).comp
        (TensorProduct.map (A g).toLinearMap (μ (QuotientGroup.mk' N g)).toLinearMap) =
        (B g).toLinearMap.comp (constituentTensorEvaluation τ ρ) := by
  let act := (MulAut.conjNormal : G →* MulAut P).comp H.subtype
  have hIncl (g : H) (a : P) : g * ι a * g⁻¹ = ι (act g a) :=
    Subtype.ext rfl
  have ha (g : H) (a : P) : A g * τ a * (A g)⁻¹ = τ (act g a) := by
    rw [← hA]
    change A g * A (ι a) * (A g)⁻¹ = A (ι (act g a))
    rw [← map_inv, ← map_mul, ← map_mul, hIncl]
  have hb (g : H) (a : P) : B g * ρ a * (B g)⁻¹ = ρ (act g a) := by
    rw [← hB]
    change B g * B (ι a) * (B g)⁻¹ = B (ι (act g a))
    rw [← map_inv, ← map_mul, ← map_mul, hIncl]
  have hN : (ι).range = N := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro h
      exact ⟨⟨g.val, h⟩, Subtype.ext rfl⟩
  let μ := constituentMultiplicityQuotientAction τ ρ A B act ha hb ι hA hB N hN
  refine ⟨μ, constituentMultiplicityQuotientAction_continuous τ ρ A B act ha hb ι hA hB N hN cA cB, ?_, ?_⟩
  · intro g f w
    exact constituentMultiplicityLinearAction_apply τ ρ A B act ha hb g f w
  · exact constituentMultiplicityQuotientEvaluation_equivariant τ ρ A B act ha hb ι hA hB N hN


end NewProof.Local.Orbit
end

/- Source port-4331/sources/StabilizerMultiplicityTensorLiftFrame.lean  sha256 864725f976bce9635cd65cac81bb12ad908d815ad1bd6e721e2872223c8b5695 -/
noncomputable section
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 380000

namespace NewProof.Local.Orbit

open LiftingCharZero.TameJordan TameJordanCentralizerDet Matrix
open scoped TensorProduct MatrixGroups

variable {R k G W V I : Type*} [CommRing R] [Field k] [Group G]
variable [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I]
variable (P H : Subgroup G) [P.Normal] (hPH : P ≤ H)
variable (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V))

local notation "M" => constituentMultiplicity τ ρ
local notation "ι" => Subgroup.inclusion hPH
local notation "N" => P.comap H.subtype

variable [TopologicalSpace R] [TopologicalSpace G]
variable [TopologicalSpace (W ≃ₗ[k] W)] [DiscreteTopology (W ≃ₗ[k] W)]
variable [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable [TopologicalSpace ((constituentMultiplicity τ ρ) ≃ₗ[k] (constituentMultiplicity τ ρ))]
variable [DiscreteTopology ((constituentMultiplicity τ ρ) ≃ₗ[k] (constituentMultiplicity τ ρ))]

/-- Apply a tame multiplicity lift on the literal quotient to the
actual Hom action. The original tensor evaluation fixes the residual
matrix frame used by induction, including the basis returned by the
tame lift. The determinant is expressed in those exact coordinates. -/
theorem lift_stabilizer_multiplicity_in_residual_tensor_frame
    (red : R →+* k) (θ : kˣ →* Rˣ)
    (A : H →* (W ≃ₗ[k] W)) (B : H →* (V ≃ₗ[k] V))
    (hA : A.comp ι = τ) (hB : B.comp ι = ρ) (cA : Continuous A) (cB : Continuous B)
    (b : Module.Basis I k W) (E : W ⊗[k] M ≃ₗ[k] V)
    (hE : E.toLinearMap = constituentTensorEvaluation τ ρ)
    (liftTame : ∀ μ₀ : H ⧸ N →* (M ≃ₗ[k] M), Continuous μ₀ →
      ∃ (n : ℕ) (m : Fin n → ℕ) (d : Module.Basis (Index m) k M)
        (μ : H ⧸ N →* GL (Index m) R),
        Continuous μ ∧ (GeneralLinearGroup.map red).comp μ = (basisMatrixAut d).comp μ₀ ∧
        ∀ g, GeneralLinearGroup.det (μ g) = θ (LinearEquiv.det (μ₀ g))) :
    ∃ (n : ℕ) (m : Fin n → ℕ)
      (μ : H ⧸ N →* GL (Index m) R) (μ₀ : H ⧸ N →* GL (Index m) k)
      (e : ((I × Index m) → k) ≃ₗ[k] V),
      Continuous μ ∧ (GeneralLinearGroup.map red).comp μ = μ₀ ∧
      (∀ q, GeneralLinearGroup.det (μ q) = θ (GeneralLinearGroup.det (μ₀ q))) ∧
      ∀ g x, e (matrixGroupLinearHom (tensorStabilizerBlock
        ((basisMatrixAut b).comp A) (μ₀.comp (QuotientGroup.mk' N)) g) x) = B g (e x) := by
  obtain ⟨μ₀, cμ₀, _, hEval⟩ := stabilizerMultiplicityQuotient P H hPH τ ρ A B hA hB cA cB
  obtain ⟨n, m, d, μ, cμ, hμ, dμ⟩ := liftTame μ₀ cμ₀
  let μ₁ := (basisMatrixAut d).comp μ₀
  let e := (b.tensorProduct d).equivFun.symm.trans E
  refine ⟨n, m, μ, μ₁, e, cμ, hμ, ?_, ?_⟩
  · intro q
    exact (dμ q).trans (congrArg θ (basisMatrixAut_det d (μ₀ q)).symm)
  · have he (g : H) : E.toLinearMap.comp
        (TensorProduct.map (A g).toLinearMap ((μ₀.comp (QuotientGroup.mk' N)) g).toLinearMap) =
        (B g).toLinearMap.comp E.toLinearMap := by rw [hE]; exact hEval g
    exact residualTensorBasis_equivariant b d A (μ₀.comp (QuotientGroup.mk' N)) B E he


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualConstituentMultiplicityLiftFrame.lean  sha256 e4d04de320ca03d5b438b55cdd05d833d4a0259047fa3c8c58e735a0b7a7f891 -/
noncomputable section
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 500000

namespace NewProof.Local.Orbit

open LiftingCharZero.TameJordan TameJordanCentralizerDet Matrix
open scoped TensorProduct MatrixGroups

variable {R k G V I J : Type*} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [Module.Finite k V]
variable [Fintype I] [Fintype J] [DecidableEq J]
variable [TopologicalSpace R] [TopologicalSpace G]
variable [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- The tame lift on the actual type stabilizer quotient applies to
the actual multiplicity module of the original Maschke type block.
Its reduction in the product frame agrees with the original
operators on the original block, and its determinant is exact. -/
theorem lift_actual_constituent_multiplicity_with_tensor_frame
    (hS : ∀ a : I, IsSimpleModule (MonoidAlgebra k P) (M a)) (hi : iSupIndep M) (a : I)
    (cρ : Continuous ρ) (H : OpenSubgroup G) (hPH : P ≤ H.toSubgroup)
    (hH : H.toSubgroup ≤ residualSubmoduleStabilizer ρ (originalConstituentTypeSubmodule P ρ M (cl a)))
    (red : R →+* k) (θ : kˣ →* Rˣ) :
    let S := constituentTypeSummand M (cl a)
    let W := actualInertiaSubmodule P ρ (M a)
    let U := actualInertiaSubmodule P ρ S
    let τ := actualInertiaSubmoduleAction P ρ (M a)
    let σ := actualInertiaSubmoduleAction P ρ S
    let C := constituentMultiplicity τ σ
    let N := P.comap H.toSubgroup.subtype
    ∀ [TopologicalSpace (W ≃ₗ[k] W)] [DiscreteTopology (W ≃ₗ[k] W)]
      [TopologicalSpace (U ≃ₗ[k] U)] [DiscreteTopology (U ≃ₗ[k] U)]
      [TopologicalSpace (C ≃ₗ[k] C)] [DiscreteTopology (C ≃ₗ[k] C)]
      (b : Module.Basis J k W) (A : H.toSubgroup →* (W ≃ₗ[k] W))
      (_ : A.comp (Subgroup.inclusion hPH) = τ) (_ : Continuous A)
      (_ : ∀ F : Module.End k W, (∀ p x, F (τ p x) = τ p (F x)) →
        ∃ c : k, F = c • LinearMap.id)
      (_ : ∀ μ₀ : H.toSubgroup ⧸ N →* (C ≃ₗ[k] C), Continuous μ₀ →
        ∃ (n : ℕ) (m : Fin n → ℕ) (d : Module.Basis (Index m) k C)
          (μ : H.toSubgroup ⧸ N →* GL (Index m) R),
          Continuous μ ∧ (GeneralLinearGroup.map red).comp μ = (basisMatrixAut d).comp μ₀ ∧
          ∀ g, GeneralLinearGroup.det (μ g) = θ (LinearEquiv.det (μ₀ g))),
    ∃ (n : ℕ) (m : Fin n → ℕ)
      (μ : H.toSubgroup ⧸ N →* GL (Index m) R) (μ₀ : H.toSubgroup ⧸ N →* GL (Index m) k)
      (e : ((J × Index m) → k) ≃ₗ[k] U),
      Continuous μ ∧ (GeneralLinearGroup.map red).comp μ = μ₀ ∧
      (∀ q, GeneralLinearGroup.det (μ q) = θ (GeneralLinearGroup.det (μ₀ q))) ∧
      ∀ g x, (e (matrixGroupLinearHom (tensorStabilizerBlock
        ((basisMatrixAut b).comp A) (μ₀.comp (QuotientGroup.mk' N)) g) x)).val =
        ρ g.val (e x).val := by
  intro S W U τ σ C N tW dW tU dU tC dC b A hA cA schur liftTame
  let B := originalStabilizerBlockAction ρ U H.toSubgroup hH
  have hB : B.comp (Subgroup.inclusion hPH) = σ := by
    apply MonoidHom.ext
    intro p
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    rfl
  have cB : Continuous B := originalStabilizerBlockAction_continuous ρ U H.toSubgroup hH cρ
  obtain ⟨E, hE⟩ := actualConstituentHomEvaluation P ρ M hS hi a schur
  obtain ⟨n, m, μ, μ₀, e, cμ, hμ, dμ, he⟩ := lift_stabilizer_multiplicity_in_residual_tensor_frame
    P H.toSubgroup hPH τ σ red θ A B hA hB cA cB b E hE liftTame
  exact ⟨n, m, μ, μ₀, e, cμ, hμ, dμ, fun g x => congrArg Subtype.val (he g x)⟩


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualConstituentOrbitFromTameFactors.lean  sha256 c13f3b7d8ece610d21d013fbe6c263e2975cb0f997bbb3256a9bfaab9d13a242 -/
noncomputable section
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000

namespace NewProof.Local.Orbit

open LiftingCharZero.TameJordan TameJordanCentralizerDet Matrix
open scoped MatrixGroups

variable {R k G V I J : Type*} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [Module.Finite k V]
variable [Fintype I] [Fintype J] [DecidableEq J]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- The normalized integral constituent and the tame lift on the
literal quotient give a continuous lift of the entire original orbit.
The multiplicity action, tensor frame and independence of coset
translates all follow from the original simple family. -/
theorem lift_actual_constituent_orbit_from_tame_factors
    (hS : ∀ a : I, IsSimpleModule (MonoidAlgebra k P) (M a))
    (hi : iSupIndep M) (ht : iSup M = ⊤) (a : I) (cρ : Continuous ρ)
    (red : R →+* k) (θ : kˣ →* Rˣ) :
    letI := actualConstituentTypeAction P ρ M hS hi ht
    let S := originalConstituentTypeSubmodule P ρ M
    let hTransport := actualConstituentTypeAction_map P ρ M hS hi ht
    let H := MulAction.stabilizer G (cl a)
    let hPH : P ≤ H := actualConstituentTypeAction_inertia_le P ρ M hS hi ht (cl a)
    let W := actualInertiaSubmodule P ρ (M a)
    let τ := actualInertiaSubmoduleAction P ρ (M a)
    let σ := actualInertiaSubmoduleAction P ρ (constituentTypeSummand M (cl a))
    let C := constituentMultiplicity τ σ
    let N := P.comap H.subtype
    ∀ [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
      [TopologicalSpace (W ≃ₗ[k] W)] [DiscreteTopology (W ≃ₗ[k] W)]
      [TopologicalSpace (S (cl a) ≃ₗ[k] S (cl a))] [DiscreteTopology (S (cl a) ≃ₗ[k] S (cl a))]
      [TopologicalSpace (C ≃ₗ[k] C)] [DiscreteTopology (C ≃ₗ[k] C)]
      (b : Module.Basis J k W) (A : H →* (W ≃ₗ[k] W))
      (_ : A.comp (Subgroup.inclusion hPH) = τ) (_ : Continuous A)
      (_ : ∀ F : Module.End k W, (∀ p x, F (τ p x) = τ p (F x)) →
        ∃ c : k, F = c • LinearMap.id)
      (Lτ : H →* GL J R) (_ : Continuous Lτ)
      (_ : (GeneralLinearGroup.map red).comp Lτ = (basisMatrixAut b).comp A)
      (_ : ∀ g, GeneralLinearGroup.det (Lτ g) = θ (GeneralLinearGroup.det (basisMatrixAut b (A g))))
      (_ : ∀ μ₀ : H ⧸ N →* (C ≃ₗ[k] C), Continuous μ₀ →
        ∃ (n : ℕ) (m : Fin n → ℕ) (d : Module.Basis (Index m) k C) (μ : H ⧸ N →* GL (Index m) R),
          Continuous μ ∧ (GeneralLinearGroup.map red).comp μ = (basisMatrixAut d).comp μ₀ ∧
          ∀ g, GeneralLinearGroup.det (μ g) = θ (LinearEquiv.det (μ₀ g))),
    ∃ (n : ℕ) (m : Fin n → ℕ) (Lift : G →* GL ((J × Index m) × (G ⧸ H)) R)
      (e : (((J × Index m) × (G ⧸ H)) → k) ≃ₗ[k] originalOrbitComponent (G := G) S (cl a)),
      Continuous Lift ∧
      (∀ g x, (e ((GeneralLinearGroup.map red (Lift g)).val *ᵥ x)).val = ρ g (e x).val) ∧
      ∀ g, GeneralLinearGroup.det (Lift g) =
        inducedSignCorrection (I := J × Index m) (actualInductionCosetFrame H) θ g *
          θ (LinearEquiv.det (originalOrbitComponentAction ρ S hTransport (cl a) g)) := by
  intro S hTransport H hPH W τ σ C N fCos eCos tW dW tU dU tC dC b A hA cA schur Lτ cLτ hLτ dLτ liftTame
  let _ := actualConstituentTypeAction P ρ M hS hi ht
  have hH : IsOpen (H : Set G) := actualConstituentTypeAction_stabilizer_open P ρ M hS hi ht cρ (cl a)
  let Hₒ : OpenSubgroup G := ⟨H, hH⟩
  have hBlock : H ≤ residualSubmoduleStabilizer ρ (S (cl a)) :=
    (actualConstituentTypeAction_stabilizer P ρ M hS hi ht (cl a)).le
  let U := actualInertiaSubmodule P ρ (constituentTypeSummand M (cl a))
  let : TopologicalSpace (U ≃ₗ[k] U) := tU
  let : DiscreteTopology (U ≃ₗ[k] U) := dU
  obtain ⟨n, m, μ, μ₀, e, cμ, hμ, dμ, he⟩ :=
    lift_actual_constituent_multiplicity_with_tensor_frame P ρ M hS hi a cρ Hₒ hPH hBlock
      red θ b A hA cA schur liftTame
  have hD : iSupIndep S := (originalConstituentTypeSubmodule_direct P ρ M hS hi ht).1
  obtain ⟨Lift, E, cLift, hred, hdet⟩ :=
    lift_original_orbit_component_tensor ρ S hTransport hD (cl a) red θ hH N Lτ
      ((basisMatrixAut b).comp A) cLτ hLτ dLτ μ μ₀ cμ hμ dμ e he
  exact ⟨n, m, Lift, E, cLift, hred, hdet⟩


end NewProof.Local.Orbit
end
