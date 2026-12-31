module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise

@[expose] public section


/-! Products of modules precomplete for a principal ideal are
precomplete for that ideal, by coordinatewise choice of a limit. -/

noncomputable section

namespace LiftingAudit

open scoped Pointwise

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] (a : R)

local notation "J" => (Ideal.span (Set.singleton a))

theorem principalPow_smulTop_pi_iff (n : ℕ) (x : I → M) :
    x ∈ J ^ n • (⊤ : Submodule R (I → M)) ↔ ∀ i, x i ∈ J ^ n • (⊤ : Submodule R M) := by
  have hpow : J ^ n = Ideal.span (Set.singleton (a ^ n)) := Ideal.span_singleton_pow a n
  have h₁ : (Ideal.span (Set.singleton (a ^ n))) • (⊤ : Submodule R (I → M)) =
      a ^ n • (⊤ : Submodule R (I → M)) := Submodule.ideal_span_singleton_smul _ _
  have h₂ : (Ideal.span (Set.singleton (a ^ n))) • (⊤ : Submodule R M) =
      a ^ n • (⊤ : Submodule R M) := Submodule.ideal_span_singleton_smul _ _
  simp only [hpow, h₁, h₂,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

theorem principalProduct_isPrecomplete [IsPrecomplete J M] :
    IsPrecomplete J (I → M) := by
  constructor
  intro f hf
  have hc (i : I) : ∀ {m n : ℕ}, m ≤ n →
      f m i ≡ f n i [SMOD (J ^ m • ⊤ : Submodule R M)] := by
    intro m n hmn
    rw [SModEq.sub_mem]
    exact (principalPow_smulTop_pi_iff a m (f m - f n)).mp ((SModEq.sub_mem).mp (hf hmn)) i
  choose y hy using fun i => IsPrecomplete.prec (I := J) (M := M) (f := fun n => f n i) inferInstance (hc i)
  refine ⟨y, fun n => (SModEq.sub_mem).mpr ?_⟩
  exact (principalPow_smulTop_pi_iff a n _).mpr (fun i => (SModEq.sub_mem).mp (hy i n))

#print axioms principalPow_smulTop_pi_iff
#print axioms principalProduct_isPrecomplete

end LiftingAudit
