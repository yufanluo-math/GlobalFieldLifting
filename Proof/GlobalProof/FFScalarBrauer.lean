module

public import GlobalProof.FFScalarReciprocity
public import GlobalProof.FFScalarFinite

@[expose] public section


/-!
# The scalar Brauer law from the finite-support trace

The trace vanishes on all sufficiently large supports. Adding one
prime proves that its invariant vanishes outside the initial support.
Changing just one prolongation proves that each value depends only on
the prime. These arguments apply to every continuous scalar class.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Selmer NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Moving.Number
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type} [Field K] {M : Frame K}

theorem trace_components {A : Type} [AddCommGroup A] (f : Branch K → A)
    (S : Finset (FinPrime K))
    (h : ∀ U : Finset (FinPrime K), S ⊆ U → ∀ t : U → Branch K,
      (∀ i, M.sites.prime (t i) = i.val) → ∑ i, f (t i) = 0) :
    ∃ u : FinPrime K → A, (∀ r, f r = u (M.sites.prime r)) ∧
      ∃ U : Finset (FinPrime K), (∀ v ∉ U, u v = 0) ∧ ∑ v ∈ U, u v = 0 := by
  let t₀ (v : FinPrime K) : Branch K := (base v,0)
  have zero (U : Finset (FinPrime K)) (sub : S ⊆ U) (t : FinPrime K → Branch K)
      (ht : ∀ v, M.sites.prime (t v) = v) : ∑ v ∈ U, f (t v) = 0 := by
    rw [← Finset.sum_attach U (fun v => f (t v))]
    exact h U sub (fun i => t i.val) (fun i => ht _)
  have baseZero (U : Finset (FinPrime K)) (sub : S ⊆ U) :=
    zero U sub t₀ (fun _ => rfl)
  refine ⟨fun v => f (t₀ v),?_,S,?_,baseZero S (Finset.Subset.refl S)⟩
  · intro r
    let v := M.sites.prime r
    let t (w : FinPrime K) := if w = v then r else t₀ w
    have hv : ∀ w, M.sites.prime (t w) = w := by
      intro w
      unfold t
      split
      · exact (show M.sites.prime r = v from rfl).trans (by symm; assumption)
      · rfl
    let U := insert v S
    have sub := Finset.subset_insert v S
    have same : ∑ w ∈ U, f (t w) = ∑ w ∈ U, f (t₀ w) :=
      (zero U sub t hv).trans (baseZero U sub).symm
    have off : ∑ w ∈ U.erase v, f (t w) = ∑ w ∈ U.erase v, f (t₀ w) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [show t w = t₀ w from if_neg (Finset.mem_erase.mp hw).1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_insert_self v S),
        ← Finset.sum_erase_add _ (fun w => f (t₀ w)) (Finset.mem_insert_self v S),
        off,show t v = r from if_pos rfl] at same
    exact add_left_cancel same
  · intro v hv
    have hu := baseZero (insert v S) (Finset.subset_insert v S)
    rw [Finset.sum_insert hv,baseZero S (Finset.Subset.refl S),add_zero] at hu
    exact hu

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
  {p j : ℕ} [Fact p.Prime] {ν : Invariant K} (T : Transitive K) (c : Cross K p)
local notation "ε₀" => NewProof.Local.cycloDigits K (AlgebraicClosure K) p j
local notation "A" => ZMod (p^j)

include F T c in
theorem Common.brauer (h : Common p ν A) (J : ScalarInvariants M.sites ε₀)
    (co : Coordinates M ν J) (inj : ∀ b, Function.Injective (J b)) :
    Brauer M.sites ε₀ J where
  local_injective := inj
  sum := by
    intro Z
    obtain ⟨z,rfl⟩ := (scalarBoundaries ε₀).mkQ_surjective Z
    obtain ⟨S,hn,hs⟩ := finite_two F M z.property.1
    apply trace_components (M := M) _ S
    intro U sub t ht
    exact h.sum_zero T c J co z (hn.mono sub)
      (fun b hb => hs b (fun e => hb (sub e))) t ht

#print axioms trace_components
#print axioms Common.brauer
end GlobalProof.FF.Scalar
end
