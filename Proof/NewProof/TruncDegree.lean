module

public import NewProof.TruncEval
public import NewProof.BlocksRead

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Degree bounds for the matrix-entry specialization on every actual
truncated multivariate polynomial ring in the argument. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded MvPolynomial Finset

variable {k D I R : Type} [CommRing k] [CommRing R] {h j n p : ℕ}

open NewProof.Blocks

theorem scalar_injective (hh : 1 ≤ h) :
    Function.Injective (scalar (k := k) (D := D) h) := by
  intro x y he
  simpa only [res_scalar] using congrArg (residue hh) he

theorem char_alg [CharP k p] (hh : 1 ≤ h) : CharP (Alg D k h) p :=
  charP_of_injective_ringHom (scalar_injective hh) p

theorem support_bound (l : D →₀ ℕ) : l.support.card ≤ Finsupp.degree l := by
  rw [Finsupp.degree_apply]
  simpa using sum_le_sum (s := l.support) (f := fun _ => 1) (g := fun i => l i)
    (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

variable [DecidableEq I]

theorem degree_monomial (h : ℕ) (l : D × I →₀ ℕ) (x : k) :
    Low (h-1) (fun s => specialize h s (project h (monomial l x))) := by
  by_cases hx : x = 0
  · simp only [hx,map_zero]
    exact Low.const _
  by_cases e : h ≤ Finsupp.degree l
  · have vanish : project h (monomial l x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((monomial_mem_pow_idealOfVars_iff h l hx).mpr e)
    simp only [vanish,map_zero]
    exact Low.const _
  apply Low.piece (l.support.image Prod.snd)
  · exact card_image_le.trans ((support_bound l).trans (by omega))
  · intro s t ht
    simp only [spec_monomial]
    apply congrArg (scalar h x * ·)
    apply Finsupp.prod_congr
    intro i hi
    simp only [assign,ht i.2 (mem_image_of_mem _ hi)]

theorem degree_entry (x : Alg (D × I) k h) :
    Low (h-1) (fun s => specialize h s x) := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Low (h-1) (fun s => specialize h s (project h z))
  rw [z.as_sum,map_sum]
  simp_rw [map_sum]
  exact Low.sum z.support _ (fun i _ => degree_monomial h i (coeff i z))

theorem read_entry [Fact p.Prime] [Finite D] [Finite k] [Module (ZMod p) (Alg D k h)]
    (x : Alg (D × I) k h) :
    Read p (cost p (h-1) (Alg D k h)) (fun s => specialize h s x) := by
  let : Finite (Alg D k h) := finite_alg
  exact (degree_entry x).read

#print axioms degree_entry
#print axioms read_entry
end NewProof.Trunc
end
