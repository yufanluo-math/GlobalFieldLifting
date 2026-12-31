module

public import Unconditional.ExtensionKernel

@[expose] public section


/-!
# Primes and decomposition-group orbits

For each right coset representative over each prime v, restrict the
translated prolongation to E. Equal primes give equal v and the same
local orbit. The construction only requires a set-theoretic choice
of representatives.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open scoped Pointwise Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Λ" => Gal(AlgebraicClosure E/E)

theorem above_conjugacy (a b : Point K) (h : prime E a = prime E b) :
    ∃ g : Λ, up E g • a.w = b.w := by
  obtain ⟨g,hg⟩ := transitive E (liftPoint E a) (liftPoint E b) h
  refine ⟨g,ValuationSubring.ext _ _ ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := (bridge E).surjective x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change ((up E g)⁻¹) (bridge E y) ∈ a.w ↔ _
  rw [← map_inv,up_bridge,lift_link E a,lift_link E b,← hg,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

theorem separate (v v' : FinPrime K) (a b : Γ)
    (h : prime E ((base v).translate a) = prime E ((base v').translate b)) :
    v = v' ∧ ∃ g : Λ, ∃ x : localGroup v, up E g * a * x.val = b := by
  have e : v = v' := by
    apply Subtype.ext
    exact (prime_below E ((base v).translate a)).symm.trans
      ((congrArg (fun t : FinPrime E => t.val.comap (algebraMap K E)) h).trans
        (prime_below E ((base v').translate b)))
  subst v'
  obtain ⟨g,hg⟩ := above_conjugacy E _ _ h
  change up E g • a • (base v).w = b • (base v).w at hg
  let t := b⁻¹ * (up E g * a)
  have ht : t ∈ D (base v) := by
    change (b⁻¹ * (up E g * a)) • (base v).w = (base v).w
    rw [mul_smul,mul_smul,hg,inv_smul_smul]
  refine ⟨rfl,g,⟨t⁻¹,(D (base v)).inv_mem ht⟩,?_⟩
  change up E g * a * (b⁻¹ * (up E g * a))⁻¹ = b
  rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]

variable {S : Finset (FinPrime K)} {T : Finset (FinPrime E)}
  {J : Subgroup ((places K).group S)}
  (ht : ∀ w, w ∈ T ↔ Above E S w)
  (cut : E.fixingSubgroup = J.comap ((places K).proj S))

include ht cut in
theorem exists_marks :
    ∃ mark : S → (places K).group S → T, ∀ v v' a b, mark v a = mark v' b →
      v = v' ∧ ∃ j : J, ∃ x : localGroup v.val, j.val * a * (places K).proj S x.val = b := by
  choose s hs using ((places K).quotient S).surjective
  let mark (v : S) (a : (places K).group S) : T :=
    ⟨prime E ((base v.val).translate (s a)),
      (ht _).mpr ((prime_above E S _).mpr v.property)⟩
  refine ⟨mark,?_⟩
  intro v v' a b e
  obtain ⟨he,g,x,hg⟩ := separate E v.val v'.val (s a) (s b) (congrArg Subtype.val e)
  refine ⟨Subtype.ext he,⟨(places K).proj S (up E g),(over_range E cut _).mp ⟨g,rfl⟩⟩,x,?_⟩
  have h := congrArg ((places K).proj S) hg
  rw [map_mul,map_mul,hs,hs] at h
  exact h

#print axioms exists_marks
end GlobalProof.FF.Extension
end
