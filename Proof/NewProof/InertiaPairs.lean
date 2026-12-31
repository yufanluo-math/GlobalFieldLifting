module

public import NewProof.InertiaShifts
public import NewProof.InertiaChoice
public import Mathlib.Data.Fintype.Sum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The positively and negatively signed primes are chosen together.
Their Frobenius values are prescribed in the original quotient, on
the splitting field, and on every old test. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => M →ₗ[A] A

local notation "Y" => (tests X σ ρ χ S)


def signed (v : I → M) : I ⊕ I → M := Sum.elim v (fun i => -v i)
def both (g : I → J) : I ⊕ I → J := Sum.elim g g

variable [DecidableEq P]
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem paired_primes [Fact p.Prime] [Finite (tests X σ ρ χ S)]
    (cheb : Chebotarev X) (cont : IsLocallyConstant (σ : G → Γ))
    (frob : ∀ r, X.prime r ∉ S → σ (X.φ r) = 1 → X.Split σ.ker r)
    (hd : IsLocallyConstant (D : G → J)) (le : D.ker ≤ σ.ker)
    (v : I → M) (span : Submodule.span A (Set.range v) = ⊤)
    (g : I → J) (lift : ∀ i, ∃ x, σ x = 1 ∧ D x = g i)
    (e : Module.Dual A (tests X σ ρ χ S)) (zero : ∀ η, Inflated D η.val → e η = 0)
    (avoid : Finset P) :
    ∃ q : I ⊕ I → B, X.Distinct q ∧ X.Avoids q (S ∪ avoid) ∧
      (∀ j, X.Split σ.ker (q j)) ∧ (∀ j, D (X.φ (q j)) = both g j) ∧
      ∀ η : Y, e η = ∑ j, η.val (X.φ (q j)) (signed v j) := by
  classical
  obtain ⟨h,hh⟩ := prescribed_shifts le v span (-e) (fun η u => by simp [zero η u])
  choose s hs hd' using lift
  let y : I ⊕ I → G := Sum.elim (fun i => s i * (h i : G)) s
  have sk (j) : σ (y j) = 1 := by
    cases j with
    | inl i =>
      change σ (s i * (h i : G)) = 1
      rw [map_mul,hs,show σ (h i) = 1 from le (h i).property,one_mul]
    | inr i => exact hs i
  have dk (j) : D (y j) = both g j := by
    cases j with
    | inl i =>
      change D (s i * (h i : G)) = g i
      rw [map_mul,hd',show D (h i) = 1 from (h i).property,mul_one]
    | inr i => exact hd' i
  have t := lc_tuple (Z := fun _ => Vd) (fun η : Y => η.val) (fun η => η.property.1)
  obtain ⟨q,dist,ha,read⟩ := read_many cheb (lc_pair (lc_pair cont hd Prod.mk) t Prod.mk)
    y (S ∪ avoid)
  refine ⟨q,dist,ha,?_,?_,?_⟩
  · intro j
    exact frob _ (fun h => ha j (mem_union_left _ h))
      ((Prod.mk.inj (Prod.mk.inj (read j)).1).1.trans (sk j))
  · intro j
    exact (Prod.mk.inj (Prod.mk.inj (read j)).1).2.trans (dk j)
  · intro η
    have ev (j) : η.val (X.φ (q j)) = η.val (y j) := congrFun (Prod.mk.inj (read j)).2 η
    simp_rw [ev]
    rw [Fintype.sum_sum_type]
    have he := hh η
    rw [LinearMap.neg_apply,neg_add_eq_zero] at he
    simp only [y,signed,Sum.elim_inl,Sum.elim_inr,fun i => right_kernel η (hs i) (h i),
      LinearMap.add_apply,map_neg,sum_add_distrib,sum_neg_distrib]
    rw [he]
    abel

#print axioms paired_primes
end NewProof.Inertia
end
