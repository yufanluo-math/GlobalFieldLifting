module

public import Unconditional.FrobResidue
public import Unconditional.FrobConstants

@[expose] public section


/-! The coset selected by the action on the full field of constants. -/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField IsLocalRing
open scoped Classical

variable {F E C : Type} [Field F] [Field E] [Field C] [Algebra C E]
    [Algebra (RatFunc F) E]

local notation "G" => Gal(E/(RatFunc F))
local notation "t₀" => algebraMap (RatFunc F) E RatFunc.X

def Preserves (C : Type) [Field C] [Algebra C E] (g : E ≃+* E) : Prop :=
  ∀ c : C, ∃ b : C, g (algebraMap C E c) = algebraMap C E b

theorem acts (x : Geom C E) (g : E ≃+* E) (q : ℕ)
    (hp : Preserves C g) (h : Matches x.1.ring g q) :
    ∀ c : C, g (algebraMap C E c) = (algebraMap C E c)^q := by
  intro c
  obtain ⟨b,hb⟩ := hp c
  have hm := h _ (x.1.algebraMap_mem c)
  rw [hb, ← map_pow, ← map_sub] at hm
  rw [hb, ← map_pow]
  apply sub_eq_zero.mp
  rw [← map_sub]
  by_contra he
  exact (x.1.ring.mem_nonunits_iff.mp hm).ne
    (x.1.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _) he)

variable [Finite C] [IsFunctionField C E] [FiniteDimensional (RatFunc F) E]
    [Normal (RatFunc F) E]

set_option maxHeartbeats 900000 in
theorem cover (ℓ : ℕ) [Fact ℓ.Prime] [CharP C ℓ] (σ : G)
    (ha : ∀ c : F, ∃ b : C, algebraMap (RatFunc F) E (RatFunc.C c) = algebraMap C E b)
    (hp : ∀ g : G, Preserves C g.toRingEquiv)
    (n : ℕ) (hn : 0 < n) (hσ : ∀ b : C, σ (algebraMap C E b) = (algebraMap C E b)^(ℓ^n))
    (x : Geom C E) (ht : t₀ ∈ x.1.ring) (he : Full ℓ n (atPoint x t₀)) :
    ∃ i : {g : G // Fixes C g.toRingEquiv},
      Matches x.1.ring (σ * i.val).toRingEquiv (ℓ^n) := by
  have hf (a : F) : algebraMap (RatFunc F) E (RatFunc.C a) ∈ x.1.ring ∧
      (atPoint x (algebraMap (RatFunc F) E (RatFunc.C a)))^(ℓ^n) =
        atPoint x (algebraMap (RatFunc F) E (RatFunc.C a)) := by
    obtain ⟨b,hb⟩ := ha a
    have hpow : (algebraMap C E b)^(ℓ^n) = algebraMap C E b := by
      rw [← hσ, ← hb, σ.commutes]
    rw [hb, atPoint_apply x (x.1.algebraMap_mem b), ← map_pow]
    exact ⟨x.1.algebraMap_mem b, congrArg _ (Subtype.ext hpow)⟩
  let i := algebraMap (RatFunc F) E
  have hn' := rational_norm x i hn ht he hf
  haveI : Finite (ResidueField (x.1.ring.comap i)) := (residue_map x i).1
  haveI : Finite (ResidueField x.1.ring) := (show Finite x.1.ResidueField from
    Module.finite_of_finite C)
  obtain ⟨g,-,hg⟩ := Chebo.normal_frobenius (K:=RatFunc F) (w:=x.1.ring)
    (v:=x.1.ring.comap i) rfl
  rw [hn'] at hg
  have hfix : Fixes C (σ⁻¹ * g).toRingEquiv := by
    intro c
    change σ.symm (g (algebraMap C E c)) = _
    rw [show g (algebraMap C E c) = _ from acts x g.toRingEquiv _ (hp g) hg c,
      ← hσ, σ.symm_apply_apply]
  refine ⟨⟨σ⁻¹ * g,hfix⟩,?_⟩
  simp only [mul_inv_cancel_left]
  exact hg

set_option maxHeartbeats 1500000 in
theorem realize (ℓ : ℕ) [Fact ℓ.Prime] [CharP C ℓ] [CharP E ℓ] (σ : G)
    (hc : algebraicClosure C E = ⊥) (ht : Transcendental C t₀)
    (ha : ∀ c : F, ∃ b : C, algebraMap (RatFunc F) E (RatFunc.C c) = algebraMap C E b)
    (hp : ∀ g : G, Preserves C g.toRingEquiv)
    (hσ : ∀ N : ℕ, ∃ n ≥ N, ∀ b : C, σ (algebraMap C E b) = (algebraMap C E b)^(ℓ^n))
    (N : ℕ) :
    ∃ n ≥ N, ∃ x : Geom C E, t₀ ∈ x.1.ring ∧ Full ℓ n (atPoint x t₀) ∧
      Matches x.1.ring σ.toRingEquiv (ℓ^n) := by
  let I := {g : G // Fixes C g.toRingEquiv}
  let b : I := ⟨1,fun _ => rfl⟩
  let g := fun i : I => i.val.toRingEquiv
  have hi : Function.Injective g :=
    fun _ _ h => Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun h z)
  have hv (i : I) : g i t₀ = t₀ := i.val.commutes _
  have hcov (M : ℕ) : ∃ m ≥ M, ∀ x : Geom C E, t₀ ∈ x.1.ring →
      Full ℓ m (atPoint x t₀) →
      ∃ i : I, Matches x.1.ring (σ * i.val).toRingEquiv (ℓ^m) := by
    obtain ⟨m,hm,hp'⟩ := hσ (M+1)
    exact ⟨m,by omega,cover ℓ σ ha hp m (by omega) hp'⟩
  simpa only [b,mul_one] using count ℓ hc g hi (fun i => i.property) ht hv
    (fun i => (σ * i.val).toRingEquiv) b hcov N

#print axioms realize
end GlobalProof.FF.Count
end
