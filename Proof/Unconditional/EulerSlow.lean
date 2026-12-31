module

public import Unconditional.EulerInputs

@[expose] public section


/-!
# Euler lower bound and finiteness for a prime-power module

The tower growth condition includes level zero. It therefore gives
finiteness of H¹ without any cohomological dimension assumption.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer
attribute [local instance 2500] Submodule.module
set_option maxRecDepth 11000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem finite_cycles_of_slow {Q : Type} [Group Q] [TopologicalSpace Q]
    (A : Selmer.Action ℤ Q) (p : ℕ) (s : Slow A p) : Finite A.cycles := by
  obtain ⟨_,_,h⟩ := s
  obtain ⟨q,_,_,fin,_⟩ := h 0
  have hq : ∀ g : Q, g ∈ q.ker := by
    intro g
    rw [MonoidHom.mem_ker]
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  apply Finite.of_injective (A.resZ q.ker.subtype continuous_subtype_val)
  intro x y he
  exact Subtype.ext (funext fun g => congrFun (congrArg Subtype.val he) ⟨g,hq g⟩)

theorem finite_one_of_slow {Q : Type} [Group Q] [TopologicalSpace Q]
    (A : Selmer.Action ℤ Q) (p : ℕ) (s : Slow A p) : Finite A.H1 := by
  haveI := finite_cycles_of_slow A p s
  exact Finite.of_surjective A.cl A.d.range.mkQ_surjective


theorem lower_global {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (s : SlowTower K p) (S : Finset (FinPrime K)) (hn : S.Nonempty)
    (T : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)) (j : ℕ)
    (fin : Finite T.M) (kill : ∀ x : T.M, p^j • x = 0) :
    Finite T.H1 ∧ (Finite T.H2 → Nat.card T.H1 ≤ Nat.card T.H2 * Nat.card T.H0) := by
  have slow := s S hn T j fin kill
  refine ⟨finite_one_of_slow T p slow,?_⟩
  intro ft
  have h : Small T := ⟨fin,finite_cycles_of_slow T p slow,ft⟩
  have he := lower T h kill slow
  have h0 : (0 : ℚ) < Nat.card T.H0 := Nat.cast_pos.mpr Nat.card_pos
  have h2 : (0 : ℚ) < Nat.card T.H2 := Nat.cast_pos.mpr Nat.card_pos
  rw [h.ratio_eq,div_le_iff₀ (mul_pos h2 h0),one_mul] at he
  exact_mod_cast he

#print axioms finite_one_of_slow
#print axioms lower_global
end GlobalProof.FF.EulerGrowth
end
