module

public import Unconditional.DescentExact

@[expose] public section



noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
open GlobalProof.FF.Shapiro LiftingAudit.FiniteSelmerExactCount
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {V : Type} {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
    {A B C : Selmer.Action ℤ Q} 

attribute [local instance 2500] Submodule.module

omit [IsTopologicalGroup Q] in
theorem trivial_two {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Selmer.Action ℤ G) (h : Subsingleton T.M) : Subsingleton T.H2 := by
  haveI : Subsingleton T.Z2 := inferInstanceAs (Subsingleton {f : G → G → T.M // f ∈ T.Z2})
  exact Function.Surjective.subsingleton T.d1.range.mkQ_surjective

theorem zero_defect (T : Selmer.Action ℤ Q) (h : Subsingleton T.M) :
    Nat.card (Defect l hl T) = 1 := by
  haveI : ∀ v, Subsingleton (atLocal l hl T v).H2 := fun v => trivial_two _ h
  haveI : Subsingleton (Tuple₂ l hl T) := inferInstanceAs (Subsingleton (∀ v, (atLocal l hl T v).H2))
  haveI : Subsingleton (Defect l hl T) :=
    Function.Surjective.subsingleton (QuotientAddGroup.mk'_surjective (loc₂ l hl T).range)
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

variable [Finite V] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p j : ℕ} [Fact p.Prime] (W : Cosets Q G)
    (ec : ∀ m : ℕ, AllEuler Q ℤ (p^m)) (le : ∀ v, ∀ m : ℕ, AllEuler (H v) ℤ (p^m))

omit [IsTopologicalGroup G] in
include ec le in
theorem induced_bound (step : Nat.card (Defect l hl (W.ind (trivial G p))) ≤ p)
    (T : Selmer.Action ℤ G) [Finite T.M] (kill : ∀ t : T.M, p^j • t = 0)
    (hp : PAction p T) :
    Nat.card (Defect l hl (W.ind T)) ≤ Nat.card T.M := by
  by_cases ha : Nontrivial T.M
  · obtain ⟨i,hi⟩ := fixed_submodule T kill hp
    haveI : Finite (cok i).M := quotientFinite i
    have ex := quotientExact i hi
    have e : Nat.card T.M = Nat.card (trivial G p).M * Nat.card (cok i).M :=
      card_exact i.map.toAddMonoidHom (proj i).map.toAddMonoidHom ex.inj ex.onto ex.exact
    rw [trivial_card] at e
    have ht : Nat.card (cok i).M < Nat.card T.M := by
      rw [e,mul_comm]
      exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
    haveI : Finite (trivial G p).M := inferInstanceAs (Finite (ZMod p))
    have kp := W.ind_kill (trivial G p) (p^1) (by rw [pow_one]; exact trivial_kill _ _)
    have kq := kill_cok i _ kill
    haveI := finite_tuple l hl (fun v => le v 1) (W.ind_fin (trivial G p)) kp
    haveI := finite_tuple l hl (fun v => le v j) (W.ind_fin (cok i)) (W.ind_kill _ _ kq)
    have h := defect_bound l hl (W.ind_exact ex)
      (ec 1 _ (W.ind_fin _) kp) (ec j _ (W.ind_fin _) (W.ind_kill _ _ kill))
      (ec j _ (W.ind_fin _) (W.ind_kill _ _ kq))
    rw [e]
    exact h.trans (Nat.mul_le_mul step
      (induced_bound step (cok i) kq (hp.cokernel i)))
  · haveI : Subsingleton T.M := not_nontrivial_iff_subsingleton.mp ha
    rw [zero_defect l hl (W.ind T) (inferInstanceAs (Subsingleton (W.X → T.M)))]
    exact Nat.card_pos
termination_by Nat.card T.M

#print axioms induced_bound
end GlobalProof.FF.Descent
end
