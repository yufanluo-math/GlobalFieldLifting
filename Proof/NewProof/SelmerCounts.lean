module

public import NewProof.SelmerLattices
public import NewProof.SelmerWideSystem
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Local numerical terms for Greenberg–Wiles from the cocycle ranks. -/

noncomputable section
namespace NewProof.Selmer
open LiftingAudit.SeedRootPowerLayers IsDiscreteValuationRing

variable {R X Y G : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Group G] [TopologicalSpace G]

lemma finite_range [Finite X] (f : X →ₗ[R] Y) : Finite f.range :=
  Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict

lemma len_map_src [Finite X] (f : X →ₗ[R] Y) :
    len R X = len R f.ker + len R f.range := by
  have : Finite f.range := finite_range f
  have h := Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
    (LinearMap.surjective_rangeRestrict f)
    (LinearMap.exact_subtype_ker_map f.rangeRestrict)
  rw [LinearMap.ker_rangeRestrict] at h
  unfold len
  rw [h, ENat.toNat_add Module.length_ne_top Module.length_ne_top]

lemma len_inf_map_src (F : Submodule R X) [Finite F] (f : X →ₗ[R] Y) :
    len R F = len R ↥(F ⊓ f.ker) + len R (F.map f) := by
  have h := len_map_src (f.comp F.subtype)
  rw [LinearMap.ker_comp, LinearMap.range_comp, F.range_subtype] at h
  have e := (Submodule.equivMapOfInjective F.subtype F.subtype_injective
    (f.ker.comap F.subtype)).length_eq
  rw [Submodule.map_comap_eq,F.range_subtype] at e
  unfold len at *
  rwa [e] at h

/-- No finiteness of the full local H¹ or full cocycle group is needed. -/
lemma cocycle_count (A : Action R G) [Finite A.M] (Z : Submodule R A.cycles) [Finite Z]
    (cobound : A.d.range ≤ Z) :
    (len R (Z.map A.cl) : ℤ) - len R A.H0 = (len R Z : ℤ) - len R A.M := by
  have e := len_inf_map_src Z A.cl
  have k : A.cl.ker = A.d.range := Submodule.ker_mkQ _
  rw [k,inf_eq_right.mpr cobound] at e
  have h : len R A.M = len R A.H0 + len R A.d.range := len_map_src A.d
  omega

section Free
variable (X) [Module.Finite R X] [Module.Free R X] [IsDomain R]

def freeLayerEquiv (π : R) (j : ℕ) :
    PowerLayer (V := X) π j ≃ₗ[R] (Fin (Module.finrank R X) → Coeff π j) := by
  let e := (Module.finBasis R X).equivFun
  let I := (Ideal.span {π} : Ideal R) ^ j
  let f : X →ₗ[R] (Fin (Module.finrank R X) → Coeff π j) :=
    LinearMap.pi (fun i => I.mkQ.comp ((LinearMap.proj i).comp e.toLinearMap))
  have value (x : X) (i : Fin (Module.finrank R X)) :
      f x i = Ideal.Quotient.mk I (e x i) := rfl
  have surj : Function.Surjective f := by
    intro y
    choose z hz using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨e.symm z,?_⟩
    funext i
    rw [value,e.apply_symm_apply]
    exact hz i
  have ker : powerLattice π j = f.ker := by
    ext x
    rw [LinearMap.mem_ker,funext_iff]
    change (∃ z : X, π ^ j • z = x) ↔ ∀ i, f x i = 0
    simp only [value,Ideal.Quotient.eq_zero_iff_mem,I,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z,rfl⟩ i
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      exact dvd_mul_right _ _
    · intro h
      choose z hz using h
      refine ⟨e.symm z,e.injective ?_⟩
      rw [map_smul,e.apply_symm_apply]
      exact funext (fun i => (hz i).symm)
  exact (Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective surj)

lemma len_free_layer [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (j : ℕ) :
    len R (PowerLayer (V := X) π j) = j * Module.finrank R X := by
  unfold len
  rw [(freeLayerEquiv X π j).length_eq,Module.length_pi_of_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Coeff
  rw [← hπ.maximalIdeal_eq, length_quotient_pow_maximalIdeal, ← Nat.cast_mul,
    ENat.toNat_natCast, mul_comm]

end Free

namespace System.Lattices
variable {V : Type} {π : R} {W : ℕ} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {D : System G π W} {loc : ∀ v, L v →* G} {hloc : ∀ v, Continuous (loc v)}
  (A : D.Lattices loc hloc) [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (R ⧸ Ideal.span {π})]

lemma local_term (hπ : Irreducible π) (j : ℕ) (hj : 0 < j) (high : j ≤ 2*W-1) (v : V)
    [Module.Finite R (A.base v)] [Module.Free R (A.base v)] :
    (len R (A.conditions.image j v) : ℤ) - len R (D.atPlace loc hloc j v).H0 =
      (j : ℤ) * Module.finrank R (A.base v) - len R (D.coeff j).M := by
  have : Finite (PowerLayer (V := A.base v) π j) := finite_layer π j
  have : Finite (A.embed j v).range := finite_range _
  have : Finite (D.atPlace loc hloc j v).M := D.finite j
  have h := len_map_src (A.embed j v)
  rw [LinearMap.ker_eq_bot.mpr (A.injective j hj high v),
    show len R (⊥ : Submodule R (PowerLayer (V := A.base v) π j)) = 0 by simp [len],
    zero_add,len_free_layer (A.base v) hπ] at h
  unfold LocalConditions.image
  rw [A.allowed j hj high v,cocycle_count _ _ (A.cobound j hj high v),← h,Nat.cast_mul]
  rfl

end System.Lattices
#print axioms len_free_layer
#print axioms cocycle_count
#print axioms System.Lattices.local_term
end NewProof.Selmer
