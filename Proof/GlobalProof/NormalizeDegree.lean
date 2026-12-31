module

public import GlobalProof.NormalizeUnits
public import GlobalProof.Conjugation
public import GlobalProof.LocalFrameAction

@[expose] public section


/-!
# A single unramified coordinate for every shift by tame inertia
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E]
  {m : ℕ} [NeZero m]

variable {K : Type} [Field K] {a : Point K}
  (C : LocalComparison a F E) (F₀ : Type) [Field F₀] [Finite F₀]
  [Algebra (RatFunc F₀) K] [FunctionField F₀ K]

include F₀

theorem inertia_degree (x : D a) (hx : x ∈ I a) :
    unramifiedDegree F E (C.e.symm x) = 1 := by
  let : IsSepClosed E := IsSepClosure.sep_closed F
  have ker : (unramifiedDegree F E).ker = inertiaGroup F E := ker_unramifiedDegree
  rw [← MonoidHom.mem_ker,ker,← C.inertia_iff F₀,C.e.apply_symm_apply]
  exact hx

theorem frobenius_degree (x : D a) (hx : ArithmeticFrobenius a x) :
    unramifiedDegree F E (C.e.symm x) = Multiplicative.ofAdd 1 := by
  let : IsSepClosed E := IsSepClosure.sep_closed F
  obtain ⟨g,hg⟩ := unramifiedDegree_surjective (K := F) (Ω := E) (Multiplicative.ofAdd 1)
  have h := inertia_degree C F₀ _ (same_frob hx (C.frobenius_of_degree F₀ hg))
  rwa [map_div,C.e.symm_apply_apply,map_div,hg,div_eq_one] at h

theorem shifted_degree (M : Frame K) (z : ℤ) :
    unramifiedDegree F E (C.e.symm (M.shiftFrob a z)) = Multiplicative.ofAdd 1 := by
  rw [Frame.shiftFrob,map_mul,map_mul,frobenius_degree C F₀ _ (M.frobenius a),
    inertia_degree C F₀ _ ((I a).zpow_mem (M.mem a) z),mul_one]

#print axioms inertia_degree
#print axioms shifted_degree
end GlobalProof.FF.Normalize
end
