module

public import NewProof.SelmerBound
public import NewProof.DiagonalBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The rational input of Lemma 10.2

Restriction to the normal principal special linear subgroup suffices
for both vanishing statements. We use the mixed characteristic
rigidity theorem of Section 7 in the scalar quotient coordinates.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit Diagonal IsLocalRing

variable {Γ H I E : Type} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H]
    [DecidableEq I] [Fintype I] [Field E] [TopologicalSpace E]

/-- Restriction to a normal subgroup with no invariant vectors detects
the vanishing of a cocycle class. -/
lemma normal_vanishing (τ : Γ →* GL I E) (u : H →* Γ) (hu : Continuous u)
    (normal : ∀ h g, ∃ h', u h * g = g * u h')
    (fixed : ∀ x, (∀ h, (τ (u h)).val *ᵥ x = x) → x = 0)
    (restricted : ∀ f : H → I → E, Continuous f →
      (∀ a b, f (a*b) = f a + (τ (u a)).val *ᵥ f b) →
      ∃ v, ∀ a, f a = (τ (u a)).val *ᵥ v - v)
    (f : Γ → Matrix I Unit E) (hf : Continuous f)
    (cross : ∀ g h, f (g*h) = f g + (τ g).val * f h) :
    ∃ v, ∀ g, f g = matrixCoboundaryFunction τ v g := by
  let F (g : Γ) (i : I) := f g i ()
  have cont : Continuous F := continuous_pi fun i => hf.matrix_elem i ()
  have ch (g h : Γ) : F (g*h) = F g + (τ g).val *ᵥ F h := by
    funext i
    unfold F
    rw [cross]
    rfl
  obtain ⟨v,hv⟩ := restricted (F ∘ u) (cont.comp hu) (by
    intro a b
    rw [Function.comp_apply,map_mul,ch]
    rfl)
  let d (g : Γ) := F g - ((τ g).val *ᵥ v - v)
  have cd (g h : Γ) : d (g*h) = d g + (τ g).val *ᵥ d h := by
    unfold d
    rw [ch,map_mul,Units.val_mul,mulVec_sub,mulVec_sub,mulVec_mulVec]
    abel
  have dz (a : H) : d (u a) = 0 := sub_eq_zero.mpr (hv a)
  refine ⟨v,fun g => ?_⟩
  have zero : d g = 0 := by
    apply fixed
    intro h
    obtain ⟨h',eq⟩ := normal h g
    have hh := congrArg d eq
    rwa [cd,cd,dz,dz,zero_add,mulVec_zero,add_zero] at hh
  have eq : F g = (τ g).val *ᵥ v - v := sub_eq_zero.mp zero
  ext i j
  cases j
  exact congrFun eq i

variable {R n : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Infinite R] [TopologicalSpace R]
    [DecidableEq n] [Fintype n] {π : R} [Algebra R E] [IsFractionRing R E]

/-- The rational coordinate change is needed only after restriction.
It is allowed to invert the rank, even at primes dividing the rank. -/
structure OnPrincipal (τ : Γ →* GL I E) (π : R) (i : n) where
  u : ↥(principalSL (n := n) π) →* Γ
  continuous : Continuous u
  normal : ∀ h g, ∃ h', u h * g = g * u h'
  change : (I → E) ≃ₗ[E] (Idx i → E)
  equiv : ∀ h x, change ((τ (u h)).val *ᵥ x) =
    (action i (inclusion (principalSL π) (algebraMap R E) h)).val *ᵥ change x

namespace OnPrincipal
variable {i : n} {τ : Γ →* GL I E} (A : OnPrincipal τ π i)

omit [TopologicalSpace E] in
lemma fixed (hπ : Irreducible π) (x : I → E) (hx : ∀ h, (τ (A.u h)).val *ᵥ x = x) :
    x = 0 := by
  let U := principalSL (n := n) π
  let X := sectionM i (A.change x)
  have hX : ∀ h : U, Congr (ad (inclusion U (algebraMap R E) h) X) X := by
    intro h
    apply (project_eq_iff i).mp
    rw [← action_vec_project,show project i X = A.change x from project_sectionM i _,
      ← A.equiv,hx]
  have inj := IsFractionRing.injective R E
  have eq := invariants inj ((mem_maximalIdeal _).mpr hπ.not_isUnit)
    ((map_ne_zero_iff _ inj).mpr hπ.ne_zero) (le_refl U) X hX
  apply A.change.injective
  have e := (project_eq_iff i).mpr eq
  rw [map_zero,show project i X = A.change x from project_sectionM i _] at e
  rw [map_zero]
  exact e

variable [IsTopologicalRing E] [T2Space E] [CharZero E] [IsTopologicalRing R]
    (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra.IsAlgebraic ℤ_[p] R]

lemma restricted (hπ : Irreducible π)
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hp : Continuous (algebraMap ℤ_[p] R))
    (hE : Continuous (algebraMap R E))
    (f : ↥(principalSL (n := n) π) → I → E) (hf : Continuous f)
    (cross : ∀ a b, f (a*b) = f a + (τ (A.u a)).val *ᵥ f b) :
    ∃ v, ∀ a, f a = (τ (A.u a)).val *ᵥ v - v := by
  let U := principalSL (n := n) π
  let σ := inclusion U (algebraMap R E)
  let F := fun h : U => sectionM i (A.change (f h))
  have cont : Continuous (fun a => A.change (f a)) := by
    have c : Continuous (fun a => LinearMap.toMatrix' A.change.toLinearMap *ᵥ f a) :=
      continuous_const.matrix_mulVec hf
    simp only [LinearMap.toMatrix'_mulVec] at c
    exact c
  have hF : Continuous F := (continuous_section i).comp cont
  have cF : Diagonal.Crossed σ F := by
    intro a b
    apply (project_eq_iff i).mp
    rw [map_add,← action_vec_project]
    unfold F
    rw [project_sectionM,project_sectionM,project_sectionM,cross,map_add,A.equiv]
  have inj := IsFractionRing.injective R E
  let _ : Nonempty n := ⟨i⟩
  obtain ⟨B,hB⟩ := rational_mixed p hinj hp inj hE ((mem_maximalIdeal _).mpr hπ.not_isUnit)
    ((map_ne_zero_iff _ inj).mpr hπ.ne_zero) (le_refl U) hF cF
  refine ⟨A.change.symm (project i B), fun a => A.change.injective ?_⟩
  rw [map_sub,A.equiv,A.change.apply_symm_apply]
  have e := (project_eq_iff i).mpr (hB a)
  unfold F boundary at e
  rwa [project_sectionM,map_sub,← action_vec_project] at e

end OnPrincipal
#print axioms normal_vanishing
#print axioms OnPrincipal.fixed
#print axioms OnPrincipal.restricted
end NewProof.Selmer
