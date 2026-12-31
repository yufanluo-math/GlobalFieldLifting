module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The last layer of a Selmer group

All lengths below are lengths of the actual finite modules.  We allow
a nonzero connecting homomorphism in each coefficient sequence.
The lengths of its images in the two orders of the sequence cancel.
-/

noncomputable section
namespace NewProof.Selmer
open LinearMap IsLocalRing

/-- Ordinary (finite) module length. Theorems using this value for arithmetic
carry finiteness hypotheses. -/
def len (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : ℕ :=
  (Module.length R M).toNat

variable {R : Type*} [CommRing R]
variable {X Y Z U V J : Type*} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup J] [Module R J]

lemma len_ker_range [Finite X] [Finite Y] (f : X →ₗ[R] Y) :
    len R X = len R f.ker + len R f.range := by
  have h := Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
    (LinearMap.surjective_rangeRestrict f)
    (LinearMap.exact_subtype_ker_map f.rangeRestrict)
  rw [LinearMap.ker_rangeRestrict] at h
  unfold len
  rw [h, ENat.toNat_add Module.length_ne_top Module.length_ne_top]

lemma len_inf_map [Finite X] [Finite Y] (F : Submodule R X) (f : X →ₗ[R] Y) :
    len R F = len R ↥(F ⊓ f.ker) + len R (F.map f) := by
  have h := len_ker_range (f.comp F.subtype)
  rw [LinearMap.ker_comp, LinearMap.range_comp, F.range_subtype] at h
  have e := (Submodule.equivMapOfInjective F.subtype F.subtype_injective
    (f.ker.comap F.subtype)).length_eq
  rw [Submodule.map_comap_eq, F.range_subtype] at e
  unfold len at *
  rwa [e] at h

/-- The predecessor and successor invariant groups account for the
kernel of coefficient inclusion on ambient first cohomology. -/
lemma len_ker_inclusion [Finite U] [Finite V] [Finite J] [Finite X] [Finite Y]
    (a : U →ₗ[R] V) (b : V →ₗ[R] J) (δ : J →ₗ[R] X) (i : X →ₗ[R] Y)
    (inj : Function.Injective a) (ab : Function.Exact a b)
    (bd : Function.Exact b δ) (di : Function.Exact δ i) :
    len R i.ker + len R V = len R U + len R J := by
  have ha := len_ker_range a
  have hb := len_ker_range b
  have hd := len_ker_range δ
  rw [LinearMap.ker_eq_bot.mpr inj, show len R (⊥ : Submodule R U) = 0 by
    simp [len]] at ha
  rw [LinearMap.exact_iff.mp ab] at hb
  rw [LinearMap.exact_iff.mp bd] at hd
  rw [LinearMap.exact_iff.mp di]
  omega

/-- Multiples of the permitted cohomology classes, inside ambient H¹. -/
def layer (π : R) (m : ℕ) (F : Submodule R X) : Submodule R X :=
  F.map (LinearMap.lsmul R X (π ^ m))

/-- Naturality of the boundary at level 2m+1 is used here. The class δ' x
belongs to F because every class killed by the upper inclusion pulls back
from the zero class. No lifting of an arbitrary Selmer class is required. -/
lemma ker_le_reduced (F : Submodule R Y) (wide : Submodule R Z)
    (r : Y →ₗ[R] X) (i : X →ₗ[R] Y) (d : U →ₗ[R] X)
    (j : Y →ₗ[R] Z) (d' : U →ₗ[R] Y)
    (di : Function.Exact d i) (dj : Function.Exact d' j)
    (natural : ∀ x, r (d' x) = d x) (pull : F = wide.comap j) :
    i.ker ≤ F.map r := by
  intro y hy
  obtain ⟨x, rfl⟩ := (di y).mp hy
  refine ⟨d' x, ?_, natural x⟩
  rw [pull]
  change j (d' x) ∈ wide
  rw [(dj (d' x)).mpr ⟨x, rfl⟩]
  exact wide.zero_mem

/-- Lemma 10.4 before identifying the last layer with a vector space.
Here m = W−1, (U,V,J) are the invariants at m,m+1,1. The H¹ spaces
(P,Y,X,Z) have widths m,m+1,1,2m+1, respectively. -/
theorem length_layer {P : Type*} [AddCommGroup P] [Module R P]
    [Finite U] [Finite V] [Finite J] [Finite P] [Finite X] [Finite Y]
    (π : R) (m : ℕ) (prev : Submodule R P) (F : Submodule R Y) (wide : Submodule R Z)
    (a : U →ₗ[R] V) (b : V →ₗ[R] J) (δ : J →ₗ[R] P) (inc : P →ₗ[R] Y)
    (r : Y →ₗ[R] X)
    (a' : J →ₗ[R] V) (b' : V →ₗ[R] U) (d : U →ₗ[R] X) (i : X →ₗ[R] Y)
    (j : Y →ₗ[R] Z) (d' : U →ₗ[R] Y)
    (inj : Function.Injective a) (ab : Function.Exact a b)
    (bd : Function.Exact b δ) (di : Function.Exact δ inc) (ir : Function.Exact inc r)
    (inj' : Function.Injective a') (ab' : Function.Exact a' b')
    (bd' : Function.Exact b' d) (di' : Function.Exact d i) (dj : Function.Exact d' j)
    (natural : ∀ x, r (d' x) = d x)
    (pull : prev = F.comap inc) (pull' : F = wide.comap j)
    (mul : i.comp r = LinearMap.lsmul R Y (π ^ m)) :
    len R (layer π m F) + len R prev = len R F := by
  have h1 := len_ker_inclusion a b δ inc inj ab bd di
  have h2 := len_ker_inclusion a' b' d i inj' ab' bd' di'
  have hprev := len_inf_map prev inc
  have hF := len_inf_map F r
  have hred := len_inf_map (F.map r) i
  have hk : inc.ker ≤ prev := by
    rw [pull]
    intro x hx
    change inc x ∈ F
    rw [show inc x = 0 from hx]
    exact F.zero_mem
  have him : prev.map inc = F ⊓ r.ker := by
    rw [pull, Submodule.map_comap_eq, LinearMap.exact_iff.mp ir, inf_comm]
  have hi := ker_le_reduced F wide r i d j d' di' dj natural pull'
  rw [inf_eq_right.mpr hk, him] at hprev
  rw [inf_eq_right.mpr hi, ← Submodule.map_comp, mul] at hred
  unfold layer
  omega

section Residue
variable [IsLocalRing R]

/-- The action of the residue field is constructed from the annihilator.
We require only that π generate the maximal ideal and that π^(m+1) kill F. -/
@[instance_reducible] def residueAction (π : R) (m : ℕ) (F : Submodule R X)
    (gen : maximalIdeal R = Ideal.span {π})
    (killed : ∀ x ∈ F, π ^ (m + 1) • x = 0) :
    Module (ResidueField R) (layer π m F) := by
  let act : R →+* Module.End R (layer π m F) := algebraMap _ _
  have zero : ∀ a ∈ maximalIdeal R, act a = 0 := by
    intro a ha
    rw [gen, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    apply LinearMap.ext
    rintro ⟨_, x, hx, rfl⟩
    apply Subtype.ext
    change (π * c) • (π ^ m • x) = (0 : X)
    rw [mul_comm π c, mul_smul, ← mul_smul π (π ^ m), ← pow_succ', killed _ hx, smul_zero]
  exact Module.compHom (layer π m F) (Ideal.Quotient.lift (maximalIdeal R) act zero)

/-- The length of the last layer is its residue-field dimension, with
the residue action induced by the given scalar action. -/
lemma dim_layer [Finite X] (π : R) (m : ℕ) (F : Submodule R X)
    (gen : maximalIdeal R = Ideal.span {π})
    (killed : ∀ x ∈ F, π ^ (m + 1) • x = 0) :
    let _ := residueAction π m F gen killed
    Module.finrank (ResidueField R) (layer π m F) = len R (layer π m F) := by
  let _ := residueAction π m F gen killed
  let _ : IsScalarTower R (ResidueField R) (layer π m F) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : Module.Finite (ResidueField R) (layer π m F) := Module.Finite.of_finite
  have surj : Function.Surjective (algebraMap R (ResidueField R)) := residue_surjective
  unfold len
  rw [Module.length_eq_of_surjective surj, Module.length_eq_finrank, ENat.toNat_natCast]

end Residue

#print axioms length_layer
#print axioms dim_layer
end NewProof.Selmer
