module

public import NewProof.LocalGenerators
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The comparison between norm estimates and congruences. The embedding
need not be definitionally the algebra map, and the valuation need not
have a prescribed normalization. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit Filter Topology

variable {R E c ι β : Type} [CommRing R] [NontriviallyNormedField E]

structure IntegralBall (j : R →+* E) (π : R) : Prop where
  injective : Function.Injective j
  integral : ∀ x : E, ‖x‖ ≤ 1 ↔ ∃ a : R, j a = x
  small : ‖j π‖ < 1
  ne : π ≠ 0

abbrev Coords (β ι : Type) := β × ι × ι

def read (j : R →+* E) (x : c → R) : c → E := fun i => j (x i)

def tuple : Cochain β ι R ≃ₗ[R] (Coords β ι → R) where
  toFun z i := z i.1 i.2.1 i.2.2
  invFun z i := Matrix.of fun a b => z (i,a,b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entriesOf (j : R →+* E) (z : Cochain β ι R) := read j (tuple z)

theorem read_add (j : R →+* E) (x y : c → R) : read j (x+y) = read j x + read j y := by
  ext i
  exact map_add j _ _

theorem read_smul (j : R →+* E) (a : R) (x : c → R) : read j (a • x) = j a • read j x := by
  ext i
  exact map_mul j _ _

theorem entriesOf_add (j : R →+* E) (x y : Cochain β ι R) :
    entriesOf j (x+y) = entriesOf j x + entriesOf j y := by
  rw [entriesOf, map_add, read_add]
  rfl

theorem entriesOf_smul (j : R →+* E) (a : R) (x : Cochain β ι R) :
    entriesOf j (a • x) = j a • entriesOf j x := by
  rw [entriesOf, map_smul, read_smul]
  rfl

namespace IntegralBall

variable {j : R →+* E} {π : R} (h : IntegralBall j π)
include h

theorem nonzero : j π ≠ 0 := fun e => h.ne (h.injective (e.trans (map_zero j).symm))

theorem positive (a : ℕ) : 0 < ‖j π‖^a := pow_pos (norm_pos_iff.mpr h.nonzero) _

theorem eventually_small {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ a : ℕ in atTop, ‖j π‖^a * C < δ := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h.small).mul_const C
  rw [zero_mul] at t
  exact t.eventually (gt_mem_nhds hδ)

theorem read_injective : Function.Injective (read j : (c → R) → c → E) :=
  fun _ _ hxy => funext fun i => h.injective (congrFun hxy i)

theorem entries_injective : Function.Injective (entriesOf j : Cochain β ι R → _) :=
  h.read_injective.comp tuple.injective

theorem read_norm [Fintype c] (x : c → R) : ‖read j x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (h.integral _).mpr ⟨x i,rfl⟩

theorem read_of_norm [Fintype c] {x : c → E} (hx : ‖x‖ ≤ 1) : ∃ y, read j y = x := by
  choose y hy using fun i => (h.integral _).mp ((norm_le_pi_norm x i).trans hx)
  exact ⟨y,funext hy⟩

theorem entries_norm [Fintype β] [Fintype ι] (x : Cochain β ι R) :
    ‖entriesOf j x‖ ≤ 1 := h.read_norm _

theorem entries_of_norm [Fintype β] [Fintype ι] {x : Coords β ι → E} (hx : ‖x‖ ≤ 1) :
    ∃ y, entriesOf j y = x := by
  obtain ⟨z,hz⟩ := h.read_of_norm hx
  exact ⟨tuple.symm z,hz⟩

theorem congr {r : ℕ} {x y : R} (hs : ‖j x - j y‖ ≤ ‖j π‖^r) :
    principalAdicMk π r x = principalAdicMk π r y := by
  have ha : ‖(j x - j y) / (j π)^r‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_iff₀ (h.positive _), one_mul]
    exact hs
  obtain ⟨z,hz⟩ := (h.integral _).mp ha
  apply Ideal.Quotient.eq.mpr
  apply (principalAdic_mem_pow_iff π).mpr
  refine ⟨z,h.injective ?_⟩
  rw [map_sub, map_mul, map_pow, hz, mul_div_cancel₀ _ (pow_ne_zero _ h.nonzero)]

theorem entries_congr [Fintype β] [Fintype ι] [DecidableEq ι] {r : ℕ} {x y : Cochain β ι R}
    (hs : ‖entriesOf j x - entriesOf j y‖ ≤ ‖j π‖^r) :
    modCochain π r x = modCochain π r y := by
  funext i
  exact Matrix.ext fun a b => h.congr
    ((norm_le_pi_norm (entriesOf j x - entriesOf j y) (i,a,b)).trans hs)

end IntegralBall
end NewProof.Local
