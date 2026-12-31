module

public import NewProof.SelmerAdic
public import NewProof.WindowAlgebra

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The fixed-support induction in Proposition 10.1

Every stage has the prescribed determinant and exact agreement with
some integral family member at each fixed place. The successor is needed
only for stages agreeing with the initial representation to depth 2W−1.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups
variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)]
  {π : R}

/-- The family is fixed at every step. Membership is required on the
original local source, with no changing target coefficient ring. -/
structure Support (π : R) (I G : Type) [Fintype I] [DecidableEq I]
    [Group G] (L : V → Type) [∀ v, Group (L v)] where
  loc : ∀ v, L v →* G
  family : ∀ v, Set (L v →* GL I R)
  δ : G →* Rˣ
  det : ∀ v, ∀ σ ∈ family v, ∀ x, GeneralLinearGroup.det (σ x) = δ (loc v x)

namespace Support
variable (S : Support π I G L)

local notation "A" n => PrincipalAdicQuotient π n

structure Stage (m : ℕ) where
  P : G →* GL I (A m)
  lc : IsLocallyConstant (P : G → GL I (A m))
  det : ∀ g, GeneralLinearGroup.det (P g) = Units.map (principalAdicMk π m) (S.δ g)
  mark : ∀ v, ∃ σ ∈ S.family v, ∀ x,
    P (S.loc v x) = GeneralLinearGroup.map (principalAdicMk π m) (σ x)

variable {S} {m n j k : ℕ}

/-- Agreement is expressed by reducing both representations to the
same height. -/
def agree (P : S.Stage m) (Q : S.Stage n) (hm : j ≤ m) (hn : j ≤ n) : Prop :=
  ∀ g, red π hm (P.P g) = red π hn (Q.P g)

omit [IsTopologicalGroup G] in
theorem agree.below {P : S.Stage m} {Q : S.Stage n} {hm : j ≤ m} {hn : j ≤ n}
    (h : agree P Q hm hn) (le : k ≤ j) :
    agree P Q (le.trans hm) (le.trans hn) := by
  intro g
  rw [← red_comp π le hm, ← red_comp π le hn, h g]

variable {N W a₀ : ℕ}

/-- All numerical conditions on a step follow uniformly from the
chosen precision. In particular a+W=m+1, even for W=2. -/
lemma step_bounds (width : 2 ≤ W) (prec : max (2*W-1) a₀ ≤ N - (W-1))
    (high : N ≤ m) :
    2*W-1 ≤ m ∧ W ≤ m - (W-1) ∧ a₀ ≤ m - (W-1) ∧ 2*W-1 ≤ m - (W-1) ∧
      m - (W-1) + W = m+1 ∧ m + 1 ≤ 2 * (m - (W-1)) := by omega

/-- The bounded loss in one successor gives stable coordinates from
height max(N,j+W−1) onwards. The construction uses only the indicated
successors on the protected congruence class. -/
theorem fixed_limit [TopologicalSpace R] [IsAdicComplete (principalAdicIdeal π) R]
    (adic : IsAdic (principalAdicIdeal π))
    (width : 2 ≤ W) (prec : max (2*W-1) a₀ ≤ N - (W-1))
    (seed : S.Stage N)
    (step : ∀ m, ∀ high : N ≤ m, ∀ P : S.Stage m,
      agree P seed (show 2*W-1 ≤ m by omega) (by omega) →
      ∃ Q : S.Stage (m+1),
        agree Q P (show m - (W-1) ≤ m+1 by omega) (by omega)) :
    ∃ ρ : G →* GL I R, Continuous ρ ∧
      (∀ g, GeneralLinearGroup.det (ρ g) = S.δ g) ∧
      (∀ j, ∀ hj : j + (W-1) ≤ N, ∀ g,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
          red π (show j ≤ N by omega) (seed.P g)) ∧
      ∀ v j, ∃ σ ∈ S.family v, ∀ x,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ (S.loc v x)) =
          GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  let B (s : ℕ) := {P : S.Stage (N+s) //
    agree P seed (show 2*W-1 ≤ N+s by omega) (by omega)}
  have next (s : ℕ) (P : B s) :
      ∃ Q : B (s+1), agree Q.val P.val (show N+s-(W-1) ≤ N+(s+1) by omega) (by omega) := by
    obtain ⟨Q, hQ⟩ := step (N+s) (by omega) P.val P.property
    have low := hQ.below (show 2*W-1 ≤ N+s-(W-1) by omega)
    exact ⟨⟨Q, fun g => (low g).trans (P.property g)⟩, hQ⟩
  let t : ∀ s, B s := fun s => Nat.rec (motive := B) ⟨seed, fun _ => rfl⟩
    (fun i P => (next i P).choose) s
  let chain : ∀ s, G →* GL I (A (N+s)) := fun s => (t s).val.P
  let J := principalAdicIdeal π
  have stable (s j : ℕ) (hj : j+(W-1) ≤ N+s) :
      bufferedReduction J N chain (s+1) j (by omega) =
      bufferedReduction J N chain s j (by omega) := by
    apply MonoidHom.ext
    exact (next s (t s)).choose_spec.below (show j ≤ N+s-(W-1) by omega)
  let ρ := bufferedAdicRepresentation J N (W-1) chain stable
  refine ⟨ρ, bufferedAdicRepresentation_continuous J N (W-1) chain stable adic
    (fun s => (t s).val.lc), fun g => bufferedAdicRepresentation_det J N (W-1)
    chain stable S.δ g (fun s => (t s).val.det g), ?_, ?_⟩
  · intro j hj g
    exact bufferedAdicRepresentation_reduce J N (W-1) chain stable 0 j hj g
  · intro v j
    let s := j+(W-1)-N
    have hj : j+(W-1) ≤ N+s := by unfold s; omega
    obtain ⟨σ, mem, hs⟩ := (t s).val.mark v
    refine ⟨σ, mem, fun x => ?_⟩
    have atLevel := bufferedAdicRepresentation_reduce J N (W-1) chain stable s j hj (S.loc v x)
    apply atLevel.trans
    change red π (show j ≤ N+s by omega) ((t s).val.P (S.loc v x)) = _
    rw [hs]
    rfl

#print axioms step_bounds
#print axioms fixed_limit
end Support
end NewProof.Selmer
