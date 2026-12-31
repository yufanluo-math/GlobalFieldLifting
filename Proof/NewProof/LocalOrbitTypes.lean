module

public import ActualGroupAlgebraIsotypicComparison
public import OriginalOrbitSummandDecomposition
public import SimpleTypeQuotientGrouping
public import SemilinearSimpleTypeTransport
public import ConstituentTypeIsotypicFrame
public import OriginalOrbitComponentInduction
public import OriginalJordanBasis
public import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
Isolated algebraic orbit calculations used in §4.1, adapted from the
earlier Lean sources below. Local section hashes refer to the original
files before namespace/import adjustments. No arithmetic input or
arithmetic application from these sources is imported here.
 - MainNumberFiveSecondTameBlocks433.lean sha256 85c5a5481f0f2c6c8a56632a3698fe1ff3c5f88e70aee77325ea9eb0ed17823b
-/
open LiftingCharZero LiftingCharZero.CHT LiftingCharZero.TameJordan TameJordanCentralizerDet

/- MainNumberFiveSecondTameBlocks433.lean, lines 32–697 -/
/- Source port-4331/sources/ResidualSubmoduleStabilizer.lean  sha256 3c8a8654d2fefb09cb0258fae61a0c28764010b5a472ef60467b049b973b8801 -/
noncomputable section

namespace NewProof.Local.Orbit

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
variable (ρ : G →* (V ≃ₗ[k] V)) (M : Submodule k V)

/-- The actual setwise stabilizer of a residual submodule. -/
def residualSubmoduleStabilizer : Subgroup G where
  carrier := {g | ∀ x : V, x ∈ M ↔ ρ g x ∈ M}
  one_mem' := by intro x; rw [map_one]; rfl
  mul_mem' := fun {g h} hg hh x => by
    rw [map_mul]
    exact (hh x).trans (hg (ρ h x))
  inv_mem' := fun {g} hg x => by
    have h : ρ g (ρ g⁻¹ x) = x := by
      change (ρ g * ρ g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hh := (hg (ρ g⁻¹ x)).symm
    rw [h] at hh
    exact hh

/-- A residual submodule that is stable under a subgroup is fixed by it
as a set, since the subgroup contains inverse elements. -/
theorem le_residualSubmoduleStabilizer (P : Subgroup G)
    (hM : ∀ g ∈ P, ∀ x ∈ M, ρ g x ∈ M) : P ≤ residualSubmoduleStabilizer ρ M := by
  intro g hg
  change ∀ x : V, x ∈ M ↔ ρ g x ∈ M
  intro x
  refine ⟨hM g hg x, fun hx => ?_⟩
  have h := hM g⁻¹ (P.inv_mem hg) (ρ g x) hx
  change (ρ g⁻¹ * ρ g) x ∈ M at h
  rwa [← map_mul, inv_mul_cancel, map_one] at h

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]

/-- The actual stabilizer of a submodule of a continuous discrete
residual representation is open. -/
def openResidualSubmoduleStabilizer (hρ : Continuous ρ) : OpenSubgroup G :=
  ⟨residualSubmoduleStabilizer ρ M,
    Subgroup.isOpen_mono (le_residualSubmoduleStabilizer ρ M ρ.ker (by
      intro g hg x hx
      change ρ g = 1 at hg
      rw [hg]
      exact hx))
      ((isOpen_discrete ({1} : Set (V ≃ₗ[k] V))).preimage hρ)⟩


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualResidualIsotypicStabilizer.lean  sha256 1d9b8d06fc096a53cc488ec40c0e338240546a9c10f4f5ef4700cd526c9d9600 -/
noncomputable section

namespace NewProof.Local.Orbit

open scoped TensorProduct

variable {k G W V : Type*} [Field k] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]
variable (ρ : G →* (V ≃ₗ[k] V)) (P : Subgroup G) (τ : P →* (W ≃ₗ[k] W))

/-- The residual constituent-generated submodule is the sum of images
of all actual `P`-equivariant maps from the prescribed constituent. -/
def residualConstituentSpan : Submodule k V :=
  ⨆ f : constituentMultiplicity τ (ρ.comp P.subtype), LinearMap.range f.1

/-- The actual evaluation map has the constituent-generated submodule
as its range. -/
theorem residualConstituentSpan_eq_range : residualConstituentSpan ρ P τ =
    LinearMap.range (constituentTensorEvaluation τ (ρ.comp P.subtype)) := by
  apply le_antisymm
  · apply iSup_le
    intro f
    rintro _ ⟨w, rfl⟩
    exact ⟨w ⊗ₜ[k] f, constituentTensorEvaluation_apply _ _ _ _⟩
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul w f =>
      rw [constituentTensorEvaluation_apply]
      exact Submodule.mem_iSup_of_mem f ⟨w, rfl⟩
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- Original `P` stabilizes the actual residual constituent-generated
space. -/
theorem le_residualConstituentSpan_stabilizer :
    P ≤ residualSubmoduleStabilizer ρ (residualConstituentSpan ρ P τ) := by
  apply le_residualSubmoduleStabilizer
  intro g hg x hx
  let n : P := ⟨g, hg⟩
  suffices hmap : (residualConstituentSpan ρ P τ).map (ρ g).toLinearMap ≤
      residualConstituentSpan ρ P τ from hmap ⟨x, hx, rfl⟩
  unfold residualConstituentSpan
  rw [Submodule.map_iSup]
  apply iSup_le
  intro f
  rintro _ ⟨y, ⟨w, rfl⟩, rfl⟩
  have hf := f.2 n w
  change f.1 (τ n w) = ρ g (f.1 w) at hf
  have hmem : f.1 (τ n w) ∈ residualConstituentSpan ρ P τ :=
    Submodule.mem_iSup_of_mem f ⟨τ n w, rfl⟩
  exact hf ▸ hmem

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace (V ≃ₗ[k] V)]
variable [DiscreteTopology (V ≃ₗ[k] V)]

/-- The setwise stabilizer of the actual constituent-generated residual
space is open and contains `P`. -/
theorem actual_residual_constituent_open_stabilizer (cρ : Continuous ρ) :
    ∃ H : OpenSubgroup G,
      H.toSubgroup = residualSubmoduleStabilizer ρ (residualConstituentSpan ρ P τ) ∧
      P ≤ H.toSubgroup :=
  ⟨openResidualSubmoduleStabilizer ρ _ cρ, rfl, le_residualConstituentSpan_stabilizer ρ P τ⟩


end NewProof.Local.Orbit
end

/- Source port-4331/sources/OriginalConstituentSpanTransport.lean  sha256 66463cb6a2d0584135bac1e6dab5c9482d402e6bf53160a080ba2719e26ae038 -/
noncomputable section
set_option maxHeartbeats 8000000

namespace NewProof.Local.Orbit

variable {k G W V W' : Type*} [Field k] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [AddCommGroup W']
variable [Module k W] [Module k V] [Module k W']
variable (ρ : G →* (V ≃ₗ[k] V)) (P : Subgroup G) [P.Normal]

/-- Transport the actual isomorphism type of a constituent by the
original group conjugation on its normal inertia subgroup. -/
def originalConjugateConstituent (g : G) (τ : P →* (W ≃ₗ[k] W)) : P →* (W ≃ₗ[k] W) :=
  τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom

private theorem constituentSpan_map_le_transport (τ : P →* (W ≃ₗ[k] W)) (g : G) :
    (residualConstituentSpan ρ P τ).map (ρ g).toLinearMap ≤
      residualConstituentSpan ρ P (originalConjugateConstituent P g τ) := by
  unfold residualConstituentSpan
  rw [Submodule.map_iSup]
  apply iSup_le
  intro f
  rintro _ ⟨x, ⟨w, rfl⟩, rfl⟩
  let f' : constituentMultiplicity (originalConjugateConstituent P g τ) (ρ.comp P.subtype) :=
    ⟨(ρ g).toLinearMap.comp f.1, by
      intro a y
      let b := MulAut.conjNormal g⁻¹ a
      change ρ g (f.1 (τ b y)) = ρ a.1 (ρ g (f.1 y))
      have he := f.2 b y
      change f.1 (τ b y) = ρ b.1 (f.1 y) at he
      rw [he]
      change (ρ g * ρ b.1) (f.1 y) = (ρ a.1 * ρ g) (f.1 y)
      rw [← map_mul, ← map_mul]
      have hb : g * b.1 = a.1 * g := by
        simp only [b, MulAut.conjNormal_apply, inv_inv]
        group
      rw [hb]⟩
  exact Submodule.mem_iSup_of_mem f' ⟨w, rfl⟩

/-- Conjugation by an original group element maps the concrete
constituent-generated subspace to the span of the conjugate type.
Both spans are the actual images of all equivariant maps. -/
theorem constituentSpan_map_transport (τ : P →* (W ≃ₗ[k] W)) (g : G) :
    (residualConstituentSpan ρ P τ).map (ρ g).toLinearMap =
      residualConstituentSpan ρ P (originalConjugateConstituent P g τ) := by
  refine le_antisymm (constituentSpan_map_le_transport ρ P τ g) ?_
  have hinv : originalConjugateConstituent P g⁻¹ (originalConjugateConstituent P g τ) = τ := by
    apply MonoidHom.ext
    intro a
    change τ (MulAut.conjNormal g⁻¹ (MulAut.conjNormal (g⁻¹)⁻¹ a)) = τ a
    have he : MulAut.conjNormal g⁻¹ (MulAut.conjNormal (g⁻¹)⁻¹ a) = a := by
      rw [inv_inv, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [he]
  have hv := constituentSpan_map_le_transport ρ P (originalConjugateConstituent P g τ) g⁻¹
  rw [hinv] at hv
  have hf := Submodule.map_mono (f := (ρ g).toLinearMap) hv
  rw [← Submodule.map_comp] at hf
  have he : (ρ g).toLinearMap.comp (ρ g⁻¹).toLinearMap = LinearMap.id := by
    ext w
    change (ρ g * ρ g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rwa [he, Submodule.map_id] at hf

omit [P.Normal] in
private theorem constituentSpan_le_of_intertwiner (τ : P →* (W ≃ₗ[k] W))
    (τ' : P →* (W' ≃ₗ[k] W')) (e : W ≃ₗ[k] W')
    (he : ∀ a w, e (τ a w) = τ' a (e w)) :
    residualConstituentSpan ρ P τ ≤ residualConstituentSpan ρ P τ' := by
  unfold residualConstituentSpan
  apply iSup_le
  intro f
  let f' : constituentMultiplicity τ' (ρ.comp P.subtype) :=
    ⟨f.1.comp e.symm.toLinearMap, by
      intro a x
      have hh : e.symm (τ' a x) = τ a (e.symm x) := e.injective (by
        change e (e.symm (τ' a x)) = e (τ a (e.symm x))
        rw [e.apply_symm_apply, he a (e.symm x), e.apply_symm_apply])
      change f.1 (e.symm (τ' a x)) = ρ a.1 (f.1 (e.symm x))
      exact (congrArg f.1 hh).trans (f.2 a (e.symm x))⟩
  rintro _ ⟨w, rfl⟩
  refine Submodule.mem_iSup_of_mem f' ⟨e w, ?_⟩
  change f.1 (e.symm (e w)) = f.1 w
  rw [e.symm_apply_apply]

omit [P.Normal] in
/-- Isomorphic original constituent types have the exact same concrete
isotypic span in the original residual space. -/
theorem constituentSpan_eq_of_intertwiner (τ : P →* (W ≃ₗ[k] W))
    (τ' : P →* (W' ≃ₗ[k] W')) (e : W ≃ₗ[k] W')
    (he : ∀ a w, e (τ a w) = τ' a (e w)) :
    residualConstituentSpan ρ P τ = residualConstituentSpan ρ P τ' := by
  have hsymm (a : P) (w : W') : e.symm (τ' a w) = τ a (e.symm w) := e.injective (by
    change e (e.symm (τ' a w)) = e (τ a (e.symm w))
    rw [e.apply_symm_apply, he a (e.symm w), e.apply_symm_apply])
  exact le_antisymm (constituentSpan_le_of_intertwiner ρ P τ τ' e he)
    (constituentSpan_le_of_intertwiner ρ P τ' τ e.symm hsymm)


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualInertiaAlgebraConjugation.lean  sha256 8f89194a0a39b7523e8d845ec6ff379e59b7204466359aac63b991f48fa0054d -/
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 400000

namespace NewProof.Local.Orbit

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))

local notation "A" => MonoidAlgebra k P
local notation "rP" => constituentAsRepresentation (ρ.comp P.subtype)
local notation "X" => Representation.asModule rP
local notation "eX" => Representation.asModuleEquiv rP

/-- The literal conjugation automorphism of the group algebra of the
normal inertia subgroup. -/
def originalInertiaAlgebraConjugation (g : G) : A ≃ₐ[k] A :=
  MonoidAlgebra.domCongr k k (MulAut.conjNormal g)

local notation "σ" => fun g => AlgEquiv.toRingEquiv (originalInertiaAlgebraConjugation (k := k) P g)

local instance conjugation_invPair (g : G) :
    RingHomInvPair (σ g).toRingHom (σ g).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (σ g)

local instance conjugation_invPair_symm (g : G) :
    RingHomInvPair (σ g).symm.toRingHom (σ g).toRingHom :=
  RingHomInvPair.symm _ _

/-- The actual residual operator is semilinear for conjugation of
the original inertia group algebra. -/
def actualInertiaAlgebraTransport (g : G) : X ≃ₛₗ[(σ g).toRingHom] X where
  toFun x := (eX).symm (ρ g (eX x))
  invFun x := (eX).symm ((ρ g).symm (eX x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' r x := by
    apply (eX).injective
    change eX ((eX).symm (ρ g (eX (r • x)))) =
      eX ((σ g) r • (eX).symm (ρ g (eX x)))
    simp only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    induction r using MonoidAlgebra.induction_on with
    | of a =>
      have ha : (σ g) (MonoidAlgebra.of k P a) =
          MonoidAlgebra.of k P (MulAut.conjNormal g a) := by
        change (MonoidAlgebra.domCongr k k (MulAut.conjNormal g)) (MonoidAlgebra.single a 1) =
          MonoidAlgebra.single (MulAut.conjNormal g a) 1
        exact MonoidAlgebra.domCongr_single (R:=k) («A»:=k) (M:=↥P) (N:=↥P) (MulAut.conjNormal g) a (1 : k)
      rw [ha, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
      change (ρ g * ρ a.val) (eX x) = (ρ (MulAut.conjNormal g a).val * ρ g) (eX x)
      rw [← map_mul, ← map_mul]
      have hga : g * a.val = (MulAut.conjNormal g a).val * g := by
        simp only [MulAut.conjNormal_apply]
        group
      rw [hga]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul a b hb =>
      change ρ g ((Representation.asAlgebraHom rP (a • b)) (eX x)) =
        (Representation.asAlgebraHom rP
          (originalInertiaAlgebraConjugation (k := k) P g (a • b))) (ρ g (eX x))
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (a • ·) hb

/-- Forget the inertia action and recover the submodule in the original
residual vector coordinates. -/
def actualInertiaSubmodule (S : Submodule A X) : Submodule k V :=
  (S.restrictScalars k).map (eX).toLinearMap

omit [P.Normal] in
theorem actualInertiaSubmodule_mem (S : Submodule A X) (v : V) :
    v ∈ actualInertiaSubmodule P ρ S ↔ (eX).symm v ∈ S :=
  Submodule.mem_map_equiv (p := S.restrictScalars k)

omit [P.Normal] in
theorem actualInertiaSubmodule_injective : Function.Injective (actualInertiaSubmodule P ρ) := by
  intro S T h
  ext x
  simpa only [actualInertiaSubmodule_mem, LinearEquiv.symm_apply_apply] using
    (show eX x ∈ actualInertiaSubmodule P ρ S ↔ eX x ∈ actualInertiaSubmodule P ρ T by rw [h])

/-- Semilinear transport becomes exactly the original residual matrix
action after writing the submodule in original vector coordinates. -/
theorem actualInertiaSubmodule_map (g : G) (S : Submodule A X) :
    (actualInertiaSubmodule P ρ S).map (ρ g).toLinearMap =
      actualInertiaSubmodule P ρ (S.map (actualInertiaAlgebraTransport P ρ g).toLinearMap) := by
  ext v
  rw [Submodule.mem_map_equiv (e := ρ g), actualInertiaSubmodule_mem, actualInertiaSubmodule_mem,
    Submodule.mem_map_equiv (e := actualInertiaAlgebraTransport P ρ g)]
  rfl

omit [P.Normal] in
theorem actualInertiaSubmodule_direct {A₀ : Type*} (M : A₀ → Submodule A X)
    (hi : iSupIndep M) (ht : (⨆ a, M a) = ⊤) :
    iSupIndep (fun a => actualInertiaSubmodule P ρ (M a)) ∧
      (⨆ a, actualInertiaSubmodule P ρ (M a)) = ⊤ := by
  let F := Submodule.restrictScalarsLatticeHom k A X
  have he : iSupIndep (fun a => (M a).restrictScalars k) := by
    intro i
    have hd := hi i
    apply disjoint_iff.mpr
    rw [show (⨆ j, ⨆ (_ : j ≠ i), (M j).restrictScalars k) =
        (⨆ j, ⨆ (_ : j ≠ i), M j).restrictScalars k from (map_iSup₂ F _).symm]
    exact (map_inf F _ _).symm.trans (congrArg F (disjoint_iff.mp hd))
  refine ⟨he.map_orderIso (Submodule.orderIsoMapComap eX), ?_⟩
  change (⨆ a, ((F (M a)).map (eX).toLinearMap)) = ⊤
  rw [← Submodule.map_iSup, ← map_iSup F M, ht]
  change (⊤ : Submodule k X).map (eX).toLinearMap = ⊤
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact (eX).surjective


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ResidualSubmoduleFamilyAction.lean  sha256 5073fbc6bfe284484b6b49b432bd33606779afea3b2fd58581fdbe2a8de52dc3 -/
noncomputable section

namespace NewProof.Local.Orbit

variable {k G V T : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : G →* (V ≃ₗ[k] V)) (S : T → Submodule k V)
variable (hinj : Function.Injective S)
variable (hperm : ∀ g a, ∃ b, S b = (S a).map (ρ g).toLinearMap)

/-- An injective family of actual submodules permuted by the residual
operators inherits precisely the original group action. -/
@[instance_reducible]
def residualSubmoduleFamilyAction : MulAction G T where
  smul g a := (hperm g a).choose
  one_smul a := by
    apply hinj
    change S ((hperm 1 a).choose) = S a
    rw [(hperm 1 a).choose_spec, map_one]
    exact Submodule.map_id _
  mul_smul g h a := by
    apply hinj
    change S ((hperm (g * h) a).choose) = S ((hperm g ((hperm h a).choose)).choose)
    rw [(hperm (g * h) a).choose_spec, (hperm g ((hperm h a).choose)).choose_spec,
      (hperm h a).choose_spec, ← Submodule.map_comp, map_mul]
    rfl

/-- The original residual operator has exactly the translated
submodule as its image in the induced family action. -/
theorem residualSubmoduleFamilyAction_map (g : G) (a : T) :
    letI := residualSubmoduleFamilyAction ρ S hinj hperm
    (S a).map (ρ g).toLinearMap = S (g • a) :=
  (hperm g a).choose_spec.symm

/-- The stabilizer for the actual permutation action is exactly the
setwise stabilizer of the actual residual submodule. -/
theorem residualSubmoduleFamilyAction_stabilizer (a : T) :
    letI := residualSubmoduleFamilyAction ρ S hinj hperm
    MulAction.stabilizer G a = residualSubmoduleStabilizer ρ (S a) := by
  let : MulAction G T := residualSubmoduleFamilyAction ρ S hinj hperm
  ext g
  change g • a = a ↔ ∀ x : V, x ∈ S a ↔ ρ g x ∈ S a
  have hm := residualSubmoduleFamilyAction_map ρ S hinj hperm g a
  constructor
  · intro h x
    rw [h] at hm
    calc
      x ∈ S a ↔ ρ g x ∈ (S a).map (ρ g).toLinearMap := by
        rw [Submodule.mem_map_equiv (e := ρ g), LinearEquiv.symm_apply_apply]
      _ ↔ ρ g x ∈ S a := by rw [hm]
  · intro h
    apply hinj
    rw [← hm]
    ext x
    rw [Submodule.mem_map_equiv (e := ρ g)]
    simpa using h ((ρ g).symm x)


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualConstituentTypeAction.lean  sha256 d28ead3c650f6da8c3bcee9f52ddec29ed9adea7ca7a304ca93eaa0474341d7a -/
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 600000

namespace NewProof.Local.Orbit

variable {k G I V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))

local notation "A" => MonoidAlgebra k P
local notation "X" => Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))

variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "T" => Quotient (constituentTypeSetoid M)
local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

omit [P.Normal] in
/-- The isotypic submodule given by an actual simple-isomorphism type,
in the original residual vector coordinates. -/
def originalConstituentTypeSubmodule (t : T) : Submodule k V :=
  actualInertiaSubmodule P ρ (constituentTypeSummand M t)

variable [Fintype I]
variable (hS : ∀ a : I, IsSimpleModule (MonoidAlgebra k P) (M a))
variable (hi : iSupIndep M) (ht : iSup M = ⊤)
include hS hi ht

omit [P.Normal] in
theorem originalConstituentTypeSubmodule_direct :
    iSupIndep (originalConstituentTypeSubmodule P ρ M) ∧
      (⨆ t, originalConstituentTypeSubmodule P ρ M t) = ⊤ := by
  obtain ⟨_, hD, hT⟩ := constituentTypeSummands_internal M hS hi ht
  exact actualInertiaSubmodule_direct P ρ _ hD hT

omit [P.Normal] in
theorem originalConstituentTypeSubmodule_injective :
    Function.Injective (originalConstituentTypeSubmodule P ρ M) := by
  obtain ⟨_, hD, _⟩ := constituentTypeSummands_internal M hS hi ht
  apply (actualInertiaSubmodule_injective P ρ).comp
  apply hD.injective
  intro t
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  have ha : IsAtom (M a) := isSimpleModule_iff_isAtom.mp (hS a)
  have hle : M a ≤ constituentTypeSummand M (cl a) :=
    le_iSup₂ (f := fun b (_ : cl b = cl a) => M b) a rfl
  exact fun hz => ha.1 (le_bot_iff.mp (hz ▸ hle))

/-- Every original residual operator sends each original isotypic
submodule to another original isotypic submodule. The new type is
the isomorphism type of the semilinear translate of a representative
simple summand, detected by an actual Maschke projection. -/
theorem originalConstituentTypeSubmodule_translated (g : G) (t : T) :
    ∃ t' : T, originalConstituentTypeSubmodule P ρ M t' =
      (originalConstituentTypeSubmodule P ρ M t).map (ρ g).toLinearMap := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  let σ := AlgEquiv.toRingEquiv (originalInertiaAlgebraConjugation (k := k) P g)
  let : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  let : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.symm _ _
  let e : X ≃ₛₗ[σ.toRingHom] X := actualInertiaAlgebraTransport P ρ g
  let U : Submodule A X := (M a).map e.toLinearMap
  let : IsSimpleModule A (M a) := hS a
  let : IsSimpleModule A U := simple_semilinear_image e (M a)
  let : Nontrivial U := IsSimpleModule.nontrivial A U
  have hu : U.subtype ≠ 0 := by
    intro he
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    apply hu
    apply U.subtype_injective
    rw [he]
    rfl
  obtain ⟨b, ⟨f⟩⟩ := type_of_embedded_simple M hS hi ht U.subtype hu
  refine ⟨cl b, ?_⟩
  unfold originalConstituentTypeSubmodule
  rw [actualInertiaSubmodule_map P ρ]
  change actualInertiaSubmodule P ρ (constituentTypeSummand M (cl b)) =
    actualInertiaSubmodule P ρ ((constituentTypeSummand M (cl a)).map e.toLinearMap)
  rw [(constituentTypeSummands_internal M hS hi ht).1 a,
    (constituentTypeSummands_internal M hS hi ht).1 b]
  apply congrArg (actualInertiaSubmodule P ρ)
  change simpleTypeHomSpan A X (M b) = (simpleTypeHomSpan A X (M a)).map e.toLinearMap
  rw [simpleTypeHomSpan_map_semilinear]
  exact simpleTypeHomSpan_eq_of_source_equiv f.symm

/-- The action of the original group on actual inertia-constituent
types. This is derived from original conjugation on the actual
residual representation. -/
@[instance_reducible]
def actualConstituentTypeAction : MulAction G T :=
  residualSubmoduleFamilyAction ρ (originalConstituentTypeSubmodule P ρ M)
    (originalConstituentTypeSubmodule_injective P ρ M hS hi ht)
    (originalConstituentTypeSubmodule_translated P ρ M hS hi ht)

theorem actualConstituentTypeAction_map (g : G) (t : T) :
    let := actualConstituentTypeAction P ρ M hS hi ht
    (originalConstituentTypeSubmodule P ρ M t).map (ρ g).toLinearMap =
      originalConstituentTypeSubmodule P ρ M (g • t) :=
  residualSubmoduleFamilyAction_map _ _ _ _ g t

theorem actualConstituentTypeAction_stabilizer (t : T) :
    let := actualConstituentTypeAction P ρ M hS hi ht
    MulAction.stabilizer G t = residualSubmoduleStabilizer ρ (originalConstituentTypeSubmodule P ρ M t) :=
  residualSubmoduleFamilyAction_stabilizer _ _ _ _ t

/-- The actual normal inertia group is contained in every type stabilizer. -/
theorem actualConstituentTypeAction_inertia_le (t : T) :
    let := actualConstituentTypeAction P ρ M hS hi ht
    P ≤ MulAction.stabilizer G t := by
  let : MulAction G T := actualConstituentTypeAction P ρ M hS hi ht
  change P ≤ MulAction.stabilizer G t
  rw [actualConstituentTypeAction_stabilizer P ρ M hS hi ht t]
  apply le_residualSubmoduleStabilizer
  intro g hg x hx
  let a : P := ⟨g, hg⟩
  let rP := constituentAsRepresentation (ρ.comp P.subtype)
  let W := constituentTypeSummand M t
  change x ∈ actualInertiaSubmodule P ρ W at hx
  change ρ g x ∈ actualInertiaSubmodule P ρ W
  rw [actualInertiaSubmodule_mem] at hx ⊢
  change rP.asModuleEquiv.symm (rP a x) ∈ W
  rw [Representation.asModuleEquiv_symm_map_rho]
  exact W.smul_mem _ hx

/-- The coset space used for induction at each actual type is finite. -/
theorem actualConstituentTypeAction_coset_finite (t : T) :
    let := actualConstituentTypeAction P ρ M hS hi ht
    Finite (G ⧸ MulAction.stabilizer G t) := by
  let : MulAction G T := actualConstituentTypeAction P ρ M hS hi ht
  let : Finite T := Finite.of_surjective (Quotient.mk (constituentTypeSetoid M)) Quotient.mk_surjective
  exact Finite.of_equiv (MulAction.orbit G t) (MulAction.orbitEquivQuotientStabilizer G t)

/-- The actual group orbits of the original inertia-constituent types
give an independent, spanning and invariant family in the original
residual representation. -/
theorem actualConstituentTypeOrbits_direct :
    let := actualConstituentTypeAction P ρ M hS hi ht
    let U := originalOrbitSummand (G := G) (originalConstituentTypeSubmodule P ρ M)
    iSupIndep U ∧ (⨆ o, U o) = ⊤ ∧ ∀ o g, (U o).map (ρ g).toLinearMap ≤ U o := by
  let : MulAction G T := actualConstituentTypeAction P ρ M hS hi ht
  obtain ⟨hD, hT⟩ := originalConstituentTypeSubmodule_direct P ρ M hS hi ht
  obtain ⟨hDO, hTO⟩ := originalOrbitSummand_direct (G := G) _ hD hT
  exact ⟨hDO, hTO, originalOrbitSummand_preserved _ ρ (actualConstituentTypeAction_map P ρ M hS hi ht)⟩

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace (V ≃ₗ[k] V)]
variable [DiscreteTopology (V ≃ₗ[k] V)]

/-- Stabilizers of the actual original inertia-constituent types are
open for continuous discrete residual data. -/
theorem actualConstituentTypeAction_stabilizer_open (cρ : Continuous ρ) (t : T) :
    let := actualConstituentTypeAction P ρ M hS hi ht
    IsOpen (MulAction.stabilizer G t : Set G) := by
  let : MulAction G T := actualConstituentTypeAction P ρ M hS hi ht
  change IsOpen (MulAction.stabilizer G t : Set G)
  rw [actualConstituentTypeAction_stabilizer P ρ M hS hi ht t]
  exact (openResidualSubmoduleStabilizer ρ _ cρ).isOpen'


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualConstituentIsotypicFrame.lean  sha256 d6a30d3c98608cebccd75c322f986c97f3ffb240056ff8435b04db0f9309722f -/
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 430000

namespace NewProof.Local.Orbit

variable {k G I V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (P : Subgroup G) (ρ : G →* (V ≃ₗ[k] V))

local notation "A" => MonoidAlgebra k P
local notation "rP" => constituentAsRepresentation (ρ.comp P.subtype)
local notation "X" => Representation.asModule rP
local notation "eX" => Representation.asModuleEquiv rP

/-- The original inertia operator on an actual inertia submodule. -/
def actualInertiaSubmoduleAction (S : Submodule A X) :
    P →* ((actualInertiaSubmodule P ρ S) ≃ₗ[k] (actualInertiaSubmodule P ρ S)) :=
  stableResidualSubmoduleAction (ρ.comp P.subtype) (actualInertiaSubmodule P ρ S) (by
    intro g
    rintro _ ⟨v, hv, rfl⟩
    change v ∈ actualInertiaSubmodule P ρ S at hv
    change rP g v ∈ actualInertiaSubmodule P ρ S
    rw [actualInertiaSubmodule_mem] at hv ⊢
    rw [Representation.asModuleEquiv_symm_map_rho]
    exact S.smul_mem _ hv)

private def actualInertiaSubmoduleEquiv (S : Submodule A X) :
    S.restrictScalars k ≃ₗ[k] actualInertiaSubmodule P ρ S :=
  Submodule.equivMapOfInjective (eX).toLinearMap (eX).injective (S.restrictScalars k)

private theorem actualInertiaSubmoduleEquiv_inertia (S : Submodule A X) (g : P)
    (x : S.restrictScalars k) :
    actualInertiaSubmoduleAction P ρ S g (actualInertiaSubmoduleEquiv P ρ S x) =
      actualInertiaSubmoduleEquiv P ρ S
        (show S.restrictScalars k from ⟨MonoidAlgebra.of k P g • (x : X), S.smul_mem _ x.property⟩) := by
  apply Subtype.ext
  change rP g (eX (x : X)) = eX (MonoidAlgebra.of k P g • (x : X))
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]

variable [Fintype I]
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- The actual original residual type block admits an inertia-equivariant
isotypic frame with the chosen original simple summand as model. -/
theorem actualConstituentIsotypicFrame (hi : iSupIndep M) (a : I) :
    let S := constituentTypeSummand M (cl a)
    let J := {j : I // cl j = cl a}
    ∃ E : (actualInertiaSubmodule P ρ S) ≃ₗ[k] (J → actualInertiaSubmodule P ρ (M a)),
      ∀ g x j, E (actualInertiaSubmoduleAction P ρ S g x) j =
        actualInertiaSubmoduleAction P ρ (M a) g (E x j) := by
  intro S J
  obtain ⟨F⟩ := constituentTypeSummand_isotypic_frame M hi a
  let f : S.restrictScalars k ≃ₗ[k] (J → (M a).restrictScalars k) := F.restrictScalars k
  let es := actualInertiaSubmoduleEquiv P ρ S
  let ea := actualInertiaSubmoduleEquiv P ρ (M a)
  let E := es.symm.trans (f.trans (LinearEquiv.piCongrRight fun _ : J => ea))
  refine ⟨E, fun g x j => ?_⟩
  obtain ⟨y, rfl⟩ := es.surjective x
  change E (actualInertiaSubmoduleAction P ρ S g (actualInertiaSubmoduleEquiv P ρ S y)) j = _
  rw [actualInertiaSubmoduleEquiv_inertia]
  change ea (f (es.symm (es ⟨MonoidAlgebra.of k P g • (y : X), S.smul_mem _ y.property⟩)) j) =
    actualInertiaSubmoduleAction P ρ (M a) g (ea (f (es.symm (es y)) j))
  rw [es.symm_apply_apply, es.symm_apply_apply]
  change ea (F ⟨MonoidAlgebra.of k P g • (y : X), S.smul_mem _ y.property⟩ j) =
    actualInertiaSubmoduleAction P ρ (M a) g (actualInertiaSubmoduleEquiv P ρ (M a) (F y j))
  have hF := congrFun (map_smul F (MonoidAlgebra.of k P g) (show S from y)) j
  exact (congrArg (fun z : M a => ea (show (M a).restrictScalars k from z)) hF).trans
    (actualInertiaSubmoduleEquiv_inertia P ρ (M a) g (F y j)).symm


end NewProof.Local.Orbit
end


/- MainNumberFiveSecondTameBlocks433.lean, lines 1965–2046 -/
/- Source port-4331/sources/ResidualConstituentTypeStabilizer.lean  sha256 0bd39038288e87f1d3d2fdd95160f2fb573757222eed8b264202457f21fd62dd -/
noncomputable section

namespace NewProof.Local.Orbit

variable {k G W V : Type*} [Field k] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]
variable (P : Subgroup G) [P.Normal] (τ : P →* (W ≃ₗ[k] W))

/-- The actual stabilizer of the isomorphism type of an original
`P`-constituent. Its membership means that transport by original group
conjugation admits an actual intertwining automorphism. -/
def residualConstituentTypeStabilizer : Subgroup G where
  carrier := {g | ∃ X : W ≃ₗ[k] W,
    ∀ a : P, X * τ a * X⁻¹ = τ (MulAut.conjNormal g a)}
  one_mem' := ⟨1, fun _ => by simp⟩
  mul_mem' := fun {g h} ⟨X, hX⟩ ⟨Y, hY⟩ => ⟨X * Y, fun a => by
    have he : MulAut.conjNormal (g * h) a = MulAut.conjNormal g (MulAut.conjNormal h a) := by
      apply Subtype.ext
      simp only [MulAut.conjNormal_apply, mul_inv_rev, mul_assoc]
    calc
      (X * Y) * τ a * (X * Y)⁻¹ = X * (Y * τ a * Y⁻¹) * X⁻¹ := by group
      _ = τ (MulAut.conjNormal (g * h) a) := by rw [hY, hX, he]⟩
  inv_mem' := fun {g} ⟨X, hX⟩ => ⟨X⁻¹, fun a => by
    let b := MulAut.conjNormal g⁻¹ a
    have hb : MulAut.conjNormal g b = a := by
      apply Subtype.ext
      simp only [b, MulAut.conjNormal_apply, inv_inv]
      group
    have h := hX b
    rw [hb] at h
    calc
      X⁻¹ * τ a * (X⁻¹)⁻¹ = X⁻¹ * (X * τ b * X⁻¹) * (X⁻¹)⁻¹ := by rw [h]
      _ = τ b := by group⟩

/-- The original inertia kernel is contained in its constituent-type
stabilizer. Its intertwiner is the constituent action itself. -/
theorem le_residualConstituentTypeStabilizer : P ≤ residualConstituentTypeStabilizer P τ := by
  intro g hg
  let b : P := ⟨g, hg⟩
  refine ⟨τ b, fun a => ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg τ (Subtype.ext rfl)

variable (ρ : G →* (V ≃ₗ[k] V)) (i : W →ₗ[k] V)
variable (hi : Function.Injective i) (hτ : ∀ a w, i (τ a w) = ρ a.1 (i w))

include hi hτ in
/-- The kernel of the original residual representation fixes the actual
constituent type, because a prescribed equivariant constituent
embedding is injective. -/
theorem ker_le_residualConstituentTypeStabilizer : ρ.ker ≤ residualConstituentTypeStabilizer P τ := by
  intro g hg
  change ρ g = 1 at hg
  refine ⟨1, fun a => ?_⟩
  rw [one_mul, inv_one, mul_one]
  ext w
  apply hi
  rw [hτ, hτ]
  change ρ a.1 (i w) = ρ (g * a.1 * g⁻¹) (i w)
  rw [map_mul, map_mul, map_inv, hg, inv_one, mul_one, one_mul]

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace (V ≃ₗ[k] V)]
variable [DiscreteTopology (V ≃ₗ[k] V)]

include hi hτ in
/-- The actual type stabilizer `G_τ` is open for the original continuous
discrete residual representation, and it contains the original `P`. -/
theorem actual_residual_type_open_stabilizer (cρ : Continuous ρ) :
    ∃ H : OpenSubgroup G,
      H.toSubgroup = residualConstituentTypeStabilizer P τ ∧ P ≤ H.toSubgroup := by
  refine ⟨⟨residualConstituentTypeStabilizer P τ, ?_⟩, rfl, le_residualConstituentTypeStabilizer P τ⟩
  exact Subgroup.isOpen_mono (ker_le_residualConstituentTypeStabilizer P τ ρ i hi hτ)
    ((isOpen_discrete ({1} : Set (V ≃ₗ[k] V))).preimage cρ)


end NewProof.Local.Orbit
end
