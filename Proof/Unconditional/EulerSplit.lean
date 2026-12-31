module

public import Unconditional.EulerLayer

@[expose] public section


/-!
# A splitting field and a power of a chosen Frobenius fixing it
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

open Filter Topology

theorem splitting {p : ℕ} [Fact p.Prime] (cross : Cross K p)
    (S : Finset (FinPrime K)) (T : NewProof.Selmer.Action ℤ ((Y).group S))
    (fin : Finite T.M) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      (∃ ζ : L, IsPrimitiveRoot ζ p) ∧
      ∀ g ∈ L.fixingSubgroup, T.act ((Y).proj S g) = 1 := by
  obtain ⟨r⟩ := Normalize.rootSequence cross
  let ζ := r.val 1
  have hz : IsPrimitiveRoot ζ p := by simpa only [pow_one] using r.primitive 1
  have ev : ∀ᶠ g : Γ in 𝓝 1, ∀ x : T.M, T.act ((Y).proj S g) x = x := by
    apply eventually_all.mpr
    intro x
    have e := ((T.lc x).comp_continuous ((Y).quotient S).continuous).eventually_eq 1
    simp only [Function.comp_apply,map_one] at e
    exact e
  have near : {g : Γ | ∀ x : T.M, T.act ((Y).proj S g) x = x} ∈ 𝓝 1 := ev
  rw [krullTopology_mem_nhds_one_iff] at near
  obtain ⟨D,fd,hD⟩ := near
  let E := IntermediateField.adjoin K {ζ}
  haveI : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let L := D ⊔ E
  have hζ : ζ ∈ L := (le_sup_right : E ≤ L) (IntermediateField.subset_adjoin K _ rfl)
  refine ⟨L,inferInstance,⟨⟨ζ,hζ⟩,?_⟩,?_⟩
  · exact IsPrimitiveRoot.of_map_of_injective (f := L.val) hz L.val.injective
  intro g hg
  have hd : g ∈ D.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    exact fun x hx => hg x ((le_sup_left : D ≤ L) hx)
  exact LinearEquiv.ext (hD hd)

theorem fixes_power (L : IntermediateField K Ω) [FiniteDimensional K L] (σ : Γ) :
    ∃ n : ℕ, 0 < n ∧ σ ^ n ∈ L.fixingSubgroup := by
  let f : ℕ → (L →ₐ[K] Ω) := fun i => (σ ^ i).toAlgHom.comp L.val
  have he : ∃ i j : ℕ, i < j ∧ f i = f j := by
    have h := not_injective_infinite_finite f
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,hij,ne⟩ := h
    rcases ne.lt_or_gt with lt | gt
    · exact ⟨i,j,lt,hij⟩
    · exact ⟨j,i,gt,hij.symm⟩
  obtain ⟨i,j,lt,hij⟩ := he
  refine ⟨j-i, Nat.sub_pos_of_lt lt, ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply (σ ^ i).injective
  rw [← AlgEquiv.mul_apply, ← pow_add,Nat.add_sub_of_le lt.le]
  exact DFunLike.congr_fun hij.symm (⟨x,hx⟩ : L)

#print axioms splitting
#print axioms fixes_power

end GlobalProof.FF.EulerGrowth
end
