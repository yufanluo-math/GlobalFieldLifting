module

public import NewProof.SelmerEvaluation
public import NewProof.SelmerScalar

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compatible primitive additive characters

One primitive character at the longest width induces primitive
characters at all shorter widths. This avoids fixing a generator of
the inverse different. The resulting Cartier duality is additive.
-/
noncomputable section
namespace NewProof.Selmer
open LiftingAudit.SeedRootPowerLayers

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {π : R} {j k m : ℕ}

lemma scalarInc_trans (π : R) (h : j ≤ k) (t : k ≤ m) (x : Coeff π j) :
    scalarInc π t (scalarInc π h x) = scalarInc π (h.trans t) x := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [scalarInc_mk,scalarInc_mk,scalarInc_mk,← mul_assoc,← pow_add,
    show m-k + (k-j) = m-j by omega]

lemma scalarInc_injective [IsDomain R] (hp : π ≠ 0) (h : j ≤ k) :
    Function.Injective (scalarInc π h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [scalarInc_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,show π^k = π^(k-j)*π^j by rw [← pow_add,Nat.sub_add_cancel h],
    mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact hx

structure Primitive (π : R) (m : ℕ) where
  χ : Coeff π m →+ RationalCircle
  primitive : ∀ x, (∀ r : R, χ (r • x) = 0) → x = 0

namespace Primitive

lemma exists_of_pos [IsDomain R] [IsDiscreteValuationRing R]
    (hπ : Irreducible π) (hm : 0 < m) : Nonempty (Primitive π m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (socle_ne_zero hπ m)
  refine ⟨χ,fun x hx => ?_⟩
  by_contra hn
  obtain ⟨r,e⟩ := reaches_socle hπ x hn
  exact hχ (e ▸ hx r)

variable (C : Primitive π m)

def lower (j : ℕ) : Coeff π j →+ RationalCircle :=
  if h : j ≤ m then C.χ.comp (scalarInc π h).toAddMonoidHom else 0

lemma lower_apply (h : j ≤ m) (x : Coeff π j) :
    C.lower j x = C.χ (scalarInc π h x) := by rw [lower,dif_pos h]; rfl

lemma lower_primitive [IsDomain R] (hπ : π ≠ 0) (h : j ≤ m) (x : Coeff π j)
    (hx : ∀ r : R, C.lower j (r • x) = 0) : x = 0 := by
  apply scalarInc_injective hπ h
  rw [map_zero]
  apply C.primitive
  intro r
  rw [← map_smul,← C.lower_apply]
  exact hx r

lemma compatible (h : j ≤ k) (t : k ≤ m) (x : Coeff π j) :
    C.lower k (scalarInc π h x) = C.lower j x := by
  rw [C.lower_apply t,C.lower_apply (h.trans t),scalarInc_trans]

lemma transpose (h : j ≤ k) (t : k ≤ m)
    (x : PowerLayer (V := V) π k) (y : PowerLayer (V := V →ₗ[R] R) π j) :
    C.lower k (evaluation π k x (incl π h y)) =
      C.lower j (evaluation π j (layerReduction π h x) y) := by
  rw [evaluation_incl,C.compatible h t]

#print axioms exists_of_pos
#print axioms lower_primitive
#print axioms transpose
end Primitive
end NewProof.Selmer
