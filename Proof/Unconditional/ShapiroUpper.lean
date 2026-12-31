module

public import Unconditional.ShapiroFixed

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]


set_option backward.isDefEq.respectTransparency false

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {p j : ℕ} [Fact p.Prime]

/-- The inequality complementary to the one obtained from the constant tower. -/
structure Upper (T : Action ℤ G) : Prop where
  small : Small T
  le : 1 ≤ ratio T

variable {A B D : Action ℤ G}

theorem Upper.extension {i : A.Hom B} {r : B.Hom D} (ex : Action.Exact i r)
    (a : Upper A) (b : Upper D) : Upper B :=
  ⟨small_extension ex a.small b.small,(one_le_mul_of_one_le_of_one_le a.le b.le).trans
    (ratio_mul_le ex a.small b.small)⟩

attribute [local instance 2500] Submodule.module

theorem Upper.zero (h : Subsingleton A.M) : Upper A := by
  haveI : Subsingleton A.cycles := inferInstanceAs (Subsingleton {f : G → A.M // f ∈ A.cycles})
  haveI : Subsingleton A.Z2 := inferInstanceAs (Subsingleton {f : G → G → A.M // f ∈ A.Z2})
  haveI : Subsingleton A.H2 := Function.Surjective.subsingleton A.d1.range.mkQ_surjective
  exact ⟨⟨inferInstance,inferInstance,inferInstance⟩,by simp [ratio]⟩

theorem Upper.of_card [Finite A.M] [Finite A.H1] [Finite A.H2]
    (h : Nat.card A.H2 * Nat.card A.H0 ≤ Nat.card A.H1) : Upper A := by
  have hs : Small A := from_cohomology inferInstance inferInstance inferInstance
  refine ⟨hs,?_⟩
  have hp : (0 : ℚ) < Nat.card A.H2 * (Nat.card A.H0 : ℚ) :=
    mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  rw [hs.ratio_eq,le_div_iff₀ hp,one_mul]
  exact_mod_cast h

theorem Upper.card (h : Upper A) : Nat.card A.H2 * Nat.card A.H0 ≤ Nat.card A.H1 := by
  haveI := h.small.fin
  haveI := h.small.fin2
  have hp : (0 : ℚ) < (Nat.card A.H2 : ℚ) * Nat.card A.H0 :=
    mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have he := h.le
  rw [h.small.ratio_eq,le_div_iff₀ hp,one_mul] at he
  exact_mod_cast he

theorem Cosets.upper (W : Cosets G H) (A : Action ℤ H) (h : Upper A) : Upper (W.ind A) := by
  haveI := h.small.fin
  haveI := h.small.fin2
  haveI := h.small.fin1
  haveI := W.ind_fin A
  haveI := Finite.of_injective _ (W.iso1 A).1
  haveI := Finite.of_injective _ (W.injective2 A)
  apply Upper.of_card
  rw [Nat.card_congr (Equiv.ofBijective _ (W.iso0 A)),Nat.card_congr (Equiv.ofBijective _ (W.iso1 A))]
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ (W.injective2 A))).trans h.card

omit [IsTopologicalGroup G] [Fact p.Prime] in
theorem PAction.cokernel (h : PAction p B) (i : A.Hom B) : PAction p (cok i) := by
  intro g
  obtain ⟨n,hn⟩ := h g
  refine ⟨n,LinearEquiv.ext (fun x => ?_)⟩
  obtain ⟨y,rfl⟩ := i.map.range.mkQ_surjective x
  change quotLinear i _ _ = _
  rw [quot_on_mk,hn]
  rfl

theorem Cosets.upper_induced (W : Cosets G H) (h : Upper (trivial H p))
    (A : Action ℤ H) [Finite A.M] (kill : ∀ x : A.M, p^j • x = 0) (hp : PAction p A) :
    Upper (W.ind A) := by
  by_cases ha : Nontrivial A.M
  · obtain ⟨i,hi⟩ := fixed_submodule A kill hp
    haveI : Finite (cok i).M := quotientFinite i
    have ex := quotientExact i hi
    have ht : Nat.card (cok i).M < Nat.card A.M := by
      have e : Nat.card A.M = Nat.card (trivial H p).M * Nat.card (cok i).M :=
        card_exact i.map.toAddMonoidHom (proj i).map.toAddMonoidHom ex.inj ex.onto ex.exact
      rw [e,trivial_card,mul_comm]
      exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
    exact Upper.extension (W.ind_exact ex) (W.upper _ h)
      (W.upper_induced h (cok i) (kill_cok i _ kill) (hp.cokernel i))
  · haveI : Subsingleton A.M := not_nontrivial_iff_subsingleton.mp ha
    exact Upper.zero (inferInstanceAs (Subsingleton (W.X → A.M)))
termination_by Nat.card A.M

#print axioms Cosets.upper_induced
end GlobalProof.FF.Shapiro
end
