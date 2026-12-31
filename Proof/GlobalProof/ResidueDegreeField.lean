module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


/-!
# The residue field of an algebraically closed valued field

Lift a monic irreducible polynomial without changing its degree.
A root of this lift belongs to the valuation ring by integral closure.
-/

noncomputable section
namespace GlobalProof.FF.ResidueDegree
open Polynomial IsLocalRing

theorem residue_closed {L : Type} [Field L] [IsAlgClosed L] (w : ValuationSubring L) :
    IsAlgClosed (ResidueField w) := by
  apply IsAlgClosed.of_exists_root
  intro P hm hi
  have hl : P ∈ lifts (residue w) :=
    (lifts_iff_coeff_lifts _).mpr (fun _ => residue_surjective _)
  obtain ⟨Q,hQ,hd,hmon⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have hn : (Q.map (algebraMap w L)).degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n:=0)
    rw [hmon.natDegree_map,hd]
    exact hi.natDegree_pos.ne'
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ hn
  have hint : IsIntegral w y := ⟨Q,hmon,by rw [← eval_map]; exact hy⟩
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hz : Q.eval z = 0 := by
    apply IsFractionRing.injective w L
    rw [map_zero,← eval₂_at_apply,← eval_map]
    exact hy
  refine ⟨residue w z,?_⟩
  rw [← hQ,eval_map,eval₂_at_apply,hz,map_zero]

#print axioms residue_closed
end GlobalProof.FF.ResidueDegree
end
