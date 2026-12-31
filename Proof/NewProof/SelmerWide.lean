module

public import NewProof.SelmerQuotients
public import Mathlib.RingTheory.Ideal.Quotient.Index

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Coefficients below a single finite precision

An action on the wide quotient canonically induces a compatible
`System`. There is no assumption of a lift past that precision.
-/

noncomputable section
namespace NewProof.Selmer
open LiftingAudit.SeedRootPowerLayers

variable {R V G : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [Group G] [TopologicalSpace G] {π : R} {i j k W : ℕ}

lemma finite_layer [Module.Finite R V] (π : R) [Finite (R ⧸ Ideal.span {π})] (j : ℕ) :
    Finite (PowerLayer (V := V) π j) := by
  have eq : (powerLattice π j : Submodule R V) =
      ((Ideal.span {π} : Ideal R)^j) • (⊤ : Submodule R V) := by
    rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
    ext y
    change (∃ x : V, π ^ j • x = y) ↔ ∃ x : V, x ∈ (⊤ : Submodule R V) ∧ π ^ j • x = y
    simp
  have : Finite (R ⧸ ((Ideal.span {π} : Ideal R)^j)) :=
    Ideal.finite_quotient_pow (Submodule.fg_span_singleton π) j
  unfold PowerLayer
  rw [eq]
  exact Submodule.finite_quotient_smul _ (Module.Finite.fg_top (R := R) (M := V))

structure Wide (G V : Type) [Group G] [TopologicalSpace G] [AddCommGroup V] [Module R V]
    (π : R) (W : ℕ) where
  width : 2 ≤ W
  top : G →* (PowerLayer (V := V) π (2*W-1) ≃ₗ[R] PowerLayer (V := V) π (2*W-1))
  orbits : ∀ x, IsLocallyConstant (fun g => top g x)

namespace Wide
variable (A : Wide G V π W)

def down (hj : j ≤ 2*W-1) (g : G) :
    PowerLayer (V := V) π j →ₗ[R] PowerLayer (V := V) π j :=
  (powerLattice π j).liftQ ((layerReduction π hj).comp
    ((A.top g).toLinearMap.comp (layerProjection π (2*W-1)))) (by
    rintro _ ⟨x,rfl⟩
    change layerReduction π hj (A.top g (layerProjection π (2*W-1) (π ^ j • x))) = 0
    rw [map_smul,map_smul,map_smul]
    exact layer_killed π j _)

lemma down_red (hj : j ≤ 2*W-1) (g : G) (x : PowerLayer (V := V) π (2*W-1)) :
    A.down hj g (layerReduction π hj x) = layerReduction π hj (A.top g x) := by
  obtain ⟨x,rfl⟩ := layerProjection_surjective π (2*W-1) x
  rfl

lemma down_one (hj : j ≤ 2*W-1) (x : PowerLayer (V := V) π j) :
    A.down hj 1 x = x := by
  obtain ⟨x,rfl⟩ := red_surjective π hj x
  rw [down_red, map_one]
  rfl

lemma down_mul (hj : j ≤ 2*W-1) (g h : G) (x : PowerLayer (V := V) π j) :
    A.down hj (g*h) x = A.down hj g (A.down hj h x) := by
  obtain ⟨x,rfl⟩ := red_surjective π hj x
  rw [down_red,down_red,down_red,map_mul]
  rfl

def downEquiv (hj : j ≤ 2*W-1) (g : G) :
    PowerLayer (V := V) π j ≃ₗ[R] PowerLayer (V := V) π j where
  __ := A.down hj g
  invFun := A.down hj g⁻¹
  left_inv x := by
    change A.down hj g⁻¹ (A.down hj g x) = x
    rw [← down_mul, inv_mul_cancel, down_one]
  right_inv x := by
    change A.down hj g (A.down hj g⁻¹ x) = x
    rw [← down_mul, mul_inv_cancel, down_one]

def downAct (hj : j ≤ 2*W-1) :
    G →* (PowerLayer (V := V) π j ≃ₗ[R] PowerLayer (V := V) π j) where
  toFun := A.downEquiv hj
  map_one' := LinearEquiv.ext (A.down_one hj)
  map_mul' g h := LinearEquiv.ext (A.down_mul hj g h)

/-- The unused indices above the wide level can be filled by the
trivial action. The module is still the indicated lattice quotient. -/
def act (j : ℕ) : G →* (PowerLayer (V := V) π j ≃ₗ[R] PowerLayer (V := V) π j) :=
  if h : j ≤ 2*W-1 then A.downAct h else 1

lemma act_red (hj : j ≤ 2*W-1) (g : G) (x : PowerLayer (V := V) π (2*W-1)) :
    A.act j g (layerReduction π hj x) = layerReduction π hj (A.top g x) := by
  rw [act,dif_pos hj]
  exact A.down_red hj g x

def coeff (j : ℕ) : Action R G where
  M := ModuleCat.of R (PowerLayer (V := V) π j)
  act := A.act j
  lc := by
    intro x
    change IsLocallyConstant (fun g => A.act j g x)
    by_cases hj : j ≤ 2*W-1
    · obtain ⟨x,rfl⟩ := red_surjective π hj x
      simp only [act_red]
      exact (A.orbits x).comp _
    · rw [act,dif_neg hj]
      exact IsLocallyConstant.const x

lemma act_red_small (ik : i ≤ k) (hk : k ≤ 2*W-1) (g : G) (x : PowerLayer (V := V) π k) :
    layerReduction π ik (A.act k g x) = A.act i g (layerReduction π ik x) := by
  have comp (z : PowerLayer (V := V) π (2*W-1)) :
      layerReduction π ik (layerReduction π hk z) = layerReduction π (ik.trans hk) z := by
    obtain ⟨z,rfl⟩ := layerProjection_surjective π (2*W-1) z
    rfl
  obtain ⟨x,rfl⟩ := red_surjective π hk x
  rw [act_red,comp,comp,act_red]

lemma act_incl (ik : i ≤ k) (hk : k ≤ 2*W-1) (g : G) (x : PowerLayer (V := V) π i) :
    incl π ik (A.act i g x) = A.act k g (incl π ik x) := by
  obtain ⟨x,rfl⟩ := red_surjective π ik x
  rw [← A.act_red_small ik hk, incl_red,incl_red,map_smul]

#print axioms coeff
#print axioms act_incl
#print axioms finite_layer
end Wide
end NewProof.Selmer
