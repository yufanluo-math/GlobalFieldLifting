module

public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


/-!
# A bound for families detected by nonsingular diagonal differences

Suppose A(i,j) is a linear map in d unknowns, is injective on the
diagonal, and has a nonzero kernel off the diagonal. If, for fixed i,
each column is linear in the same e functions of j, there are at most
e^d indices. Indeed, retract the map on the diagonal and take a
determinant. Expanding the determinant factors the resulting diagonal
matrix through the space of monomials of degree d in e coordinates.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

private theorem dot_count {k I J : Type} [Field k] [Finite I] [Fintype J]
    (u v : I → J → k) (hn : ∀ i, u i ⬝ᵥ v i ≠ 0)
    (hz : ∀ i j, i ≠ j → u i ⬝ᵥ v j = 0) :
    Nat.card I ≤ Fintype.card J := by
  classical
  letI := Fintype.ofFinite I
  have hi : LinearIndependent k u := by
    rw [Fintype.linearIndependent_iff]
    intro a h i
    have hv := congrArg (fun w => w ⬝ᵥ v i) h
    change (∑ j, a j • u j) ⬝ᵥ v i = 0 ⬝ᵥ v i at hv
    rw [sum_dotProduct,zero_dotProduct,Finset.sum_eq_single i] at hv
    · rw [smul_dotProduct,smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_right (hn i)
    · intro j _ hji
      rw [smul_dotProduct,hz j i hji,smul_zero]
    · simp
  rw [Nat.card_eq_fintype_card]
  simpa using hi.fintype_card_le_finrank

private theorem det_count {k I D E : Type} [Field k] [Finite I]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (X : I → E) (A : I → I → D →ₗ[k] D)
    (hd : ∀ i, A i i = LinearMap.id)
    (ho : ∀ i j, i ≠ j → ∃ z, z ≠ 0 ∧ A i j z = 0)
    (hc : ∀ i z, ∃ f : E →ₗ[k] D, ∀ j, f (X j) = A i j z) :
    Nat.card I ≤ finrank k E ^ finrank k D := by
  classical
  let d := Fin (finrank k D)
  let e := Fin (finrank k E)
  let b := finBasis k D
  let c := finBasis k E
  choose f hf using hc
  let t (i : I) (r s : d) (l : e) := b.repr (f i (b s) (c l)) r
  let u (i : I) (a : d → e) := ∑ σ : Equiv.Perm d, ((Equiv.Perm.sign σ : ℤ) : k) *
    ∏ s, t i (σ s) s (a s)
  let v (j : I) (a : d → e) := ∏ s, c.repr (X j) (a s)
  have ht (i j : I) (r s : d) :
      LinearMap.toMatrix b b (A i j) r s = ∑ l : e, t i r s l * c.repr (X j) l := by
    rw [LinearMap.toMatrix_apply,← hf i (b s) j]
    calc
      _ = b.repr (f i (b s) (∑ l : e, c.repr (X j) l • c l)) r := by
          rw [c.sum_repr]
      _ = _ := by simp only [map_sum,map_smul,Finsupp.finsetSum_apply,
        Finsupp.smul_apply,smul_eq_mul,t,mul_comm]
  have he (i j : I) : u i ⬝ᵥ v j = (A i j).det := by
    rw [← LinearMap.det_toMatrix b,Matrix.det_apply',dotProduct]
    simp only [u,v,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [ht]
    rw [Fintype.prod_sum (κ:=fun _ : d => e),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_mul_distrib,mul_assoc]
  suffices Nat.card I ≤ Fintype.card (d → e) by simpa [d,e] using this
  apply dot_count u v
  · intro i
    rw [he,hd]
    simp
  · intro i j hij
    rw [he,LinearMap.det_eq_zero_iff_ker_ne_bot]
    obtain ⟨z,hn,hz⟩ := ho i j hij
    exact fun h => hn ((LinearMap.ker_eq_bot'.mp h) z hz)

theorem diagonal_count {k I D E W : Type} [Field k] [Finite I]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup W] [Module k W]
    (X : I → E) (A : I → I → D →ₗ[k] W)
    (hd : ∀ i z, A i i z = 0 → z = 0)
    (ho : ∀ i j, i ≠ j → ∃ z, z ≠ 0 ∧ A i j z = 0)
    (hc : ∀ i z, ∃ f : E →ₗ[k] W, ∀ j, f (X j) = A i j z) :
    Nat.card I ≤ finrank k E ^ finrank k D := by
  choose g hg using fun i =>
    (A i i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr (hd i))
  refine det_count X (fun i j => (g i).comp (A i j)) hg ?_ ?_
  · intro i j h
    obtain ⟨z,hn,hz⟩ := ho i j h
    exact ⟨z,hn,by rw [LinearMap.comp_apply,hz,map_zero]⟩
  · intro i z
    obtain ⟨f,hf⟩ := hc i z
    exact ⟨(g i).comp f,fun j => by rw [LinearMap.comp_apply,hf,LinearMap.comp_apply]⟩

#print axioms diagonal_count
end GlobalProof.FF.EulerGrowth
end
