module

public import Unconditional.CGDivisorDegree
public import GlobalProof.CheboNormal

@[expose] public section


/-!
# Valuations with a specified residue embedding

A point records a prime and an embedding of the residue field into the
algebraic closure of the constants. The choice of embedding lets us count
points separately even when the underlying prime is the same.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField IsLocalRing Polynomial
open scoped Classical

variable {C E : Type} [Field C] [Field E] [Algebra C E]

abbrev Geom (C E : Type) [Field C] [Field E] [Algebra C E] :=
  Σ v : Place C E, v.ResidueField →ₐ[C] AlgebraicClosure C

def res (v : Place C E) : v.ring →ₐ[C] v.ResidueField where
  toRingHom := residue v.ring
  commutes' _ := rfl

def eval (x : Geom C E) : x.1.ring →ₐ[C] AlgebraicClosure C := x.2.comp (res x.1)

def atPoint (x : Geom C E) (b : E) : AlgebraicClosure C :=
  if h : b ∈ x.1.ring then eval x ⟨b,h⟩ else 0

theorem atPoint_apply (x : Geom C E) {b : E} (h : b ∈ x.1.ring) :
    atPoint x b = eval x ⟨b,h⟩ := dif_pos h

theorem eval_zero (x : Geom C E) (b : x.1.ring) :
    eval x b = 0 ↔ b.val ∈ x.1.ring.nonunits := by
  change x.2 (residue x.1.ring b) = 0 ↔ _
  rw [map_eq_zero_iff x.2 x.2.injective, residue_eq_zero_iff,
    ValuationSubring.coe_mem_nonunits_iff]

theorem eval_equal (x : Geom C E) (b d : x.1.ring) :
    eval x b = eval x d ↔ b.val - d.val ∈ x.1.ring.nonunits := by
  rw [← sub_eq_zero, ← map_sub, eval_zero]
  rfl

private theorem transfer (v : Place C E) (P : C[X]) {t : E} (h : t ∈ v.ring)
    (small : aeval t P ∈ v.ring.nonunits) :
    aeval (res v ⟨t,h⟩) P = 0 := by
  let z : v.ring := ⟨t,h⟩
  rw [aeval_algHom_apply]
  change residue v.ring (aeval z P) = 0
  rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
  change algebraMap v.ring E (aeval z P) ∈ v.ring.nonunits
  rw [← aeval_algebraMap_apply]
  exact small

private theorem place_at_root {t : E} (ht : Transcendental C t)
    (a : AlgebraicClosure C) :
    ∃ v : Place C E, ∃ h : t ∈ v.ring,
      aeval (res v ⟨t,h⟩) (minpoly C a) = 0 := by
  let P := minpoly C a
  have ha : IsIntegral C a := Algebra.IsIntegral.isIntegral a
  have hP : P ≠ 0 := minpoly.ne_zero ha
  let f : C[X] →ₐ[C] E := aeval t
  have hf : Function.Injective f := transcendental_iff_injective.mp ht
  let A := f.range.toSubring
  let u : A := ⟨f P, ⟨P,rfl⟩⟩
  have hI : (Ideal.span {u} : Ideal A) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨z,hz⟩ := hu.exists_right_inv
    obtain ⟨Q,hQ⟩ := (show z.val ∈ f.range from z.property)
    have he : P * Q = 1 := by
      apply hf
      change f Q = z.val at hQ
      rw [map_mul, map_one, hQ]
      exact congrArg Subtype.val hz
    have h := congrArg (aeval a) he
    rw [map_mul, map_one, show aeval a P = 0 from minpoly.aeval C a, zero_mul] at h
    exact zero_ne_one h
  obtain ⟨R, hA, hu⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have small : f P ∈ R.nonunits := hu ⟨u, Ideal.subset_span (Set.mem_singleton u), rfl⟩
  have nt : R ≠ ⊤ := by
    intro h
    have hn := (R.mem_nonunits_iff_or.mp small).resolve_left
      (fun h => hP (hf (h.trans (map_zero f).symm)))
    exact hn (by rw [h]; exact ValuationSubring.mem_top _)
  let v : Place C E := ⟨R,nt,fun c => hA (show algebraMap C E c ∈ f.range from
    ⟨Polynomial.C c, aeval_C _ _⟩)⟩
  have h : t ∈ v.ring := hA (show t ∈ f.range from ⟨X,aeval_X _⟩)
  exact ⟨v,h,transfer v P h small⟩

variable [IsFunctionField C E]

theorem point_over {t : E} (ht : Transcendental C t) (a : AlgebraicClosure C) :
    ∃ x : Geom C E, t ∈ x.1.ring ∧ atPoint x t = a := by
  obtain ⟨v,h,he⟩ := place_at_root ht a
  have ha : IsIntegral C a := Algebra.IsIntegral.isIntegral a
  have hmin := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha) he (minpoly.monic ha)
  obtain ⟨θ,hθ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (F:=C) (E:=v.ResidueField) (K:=AlgebraicClosure C)
    (fun s => ⟨IsIntegral.of_finite C s, IsAlgClosed.splits _⟩)
    (x:=res v ⟨t,h⟩) (y:=a) (by rw [← hmin]; exact minpoly.aeval C a)
  exact ⟨⟨v,θ⟩,h,(atPoint_apply ⟨v,θ⟩ h).trans hθ⟩

#print axioms point_over
end GlobalProof.FF.Count
end
