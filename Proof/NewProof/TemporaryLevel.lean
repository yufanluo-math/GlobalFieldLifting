module

public import NewProof.DiagonalTriples

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Transport to the power-series coordinates at the width

An identification respecting the uniformizer at height w+1 induces an
identification at height w. No further compatibility is imposed.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Diagonal PowerSeries
variable {R S k : Type} [CommRing R] [CommRing S] [Field k] {π : R} {ϖ : S}
    {I : Ideal R} {H : Ideal S} {w m : ℕ}

/-- A map of the upper quotient that respects the uniformizers descends. -/
theorem descend (hi : I = Ideal.span {π}) (hh : H = Ideal.span {ϖ})
    (s : trunc I (w+1) →+* trunc H (w+1)) (hs : s (proj I (w+1) π) = proj H (w+1) ϖ) :
    ∃ f : trunc I w →+* trunc H w, ∀ x,
      f (red I (Nat.le_succ w) x) = red H (Nat.le_succ w) (s x) := by
  let q := (red H (Nat.le_succ w)).comp (s.comp (proj I (w+1)))
  have h : I^w ≤ RingHom.ker q := by
    rw [hi,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow]
    have e : q π = proj H w ϖ := by
      unfold q
      rw [RingHom.comp_apply,RingHom.comp_apply,hs]; rfl
    rw [e,← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hh,Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  refine ⟨Ideal.Quotient.lift _ q (fun _ h' => h h'),fun x => ?_⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem descend_equiv (hi : I = Ideal.span {π}) (hh : H = Ideal.span {ϖ})
    (s : trunc I (w+1) ≃+* trunc H (w+1)) (hs : s (proj I (w+1) π) = proj H (w+1) ϖ) :
    ∃ e : trunc I w ≃+* trunc H w, ∀ x,
      e (red I (Nat.le_succ w) x) = red H (Nat.le_succ w) (s x) := by
  obtain ⟨f,hf⟩ := descend hi hh s.toRingHom hs
  obtain ⟨g,hg⟩ := descend hh hi s.symm.toRingHom (s.symm_apply_eq.mpr hs.symm)
  have h₁ : Function.LeftInverse g f := by
    intro x
    obtain ⟨y,rfl⟩ := (show Function.Surjective (red I (Nat.le_succ w))
      from Ideal.Quotient.factor_surjective _) x
    rw [hf,hg]
    exact congrArg _ (s.symm_apply_apply y)
  have h₂ : Function.RightInverse g f := by
    intro x
    obtain ⟨y,rfl⟩ := (show Function.Surjective (red H (Nat.le_succ w))
      from Ideal.Quotient.factor_surjective _) x
    rw [hg,hf]
    exact congrArg _ (s.apply_symm_apply y)
  exact ⟨⟨⟨f,g,h₁,h₂⟩,map_mul f,map_add f⟩,hf⟩

theorem level_equiv (hi : I = Ideal.span {π})
    (s : trunc I (w+1) ≃+* Level k (w+1)) (hs : level k (w+1) X = s (proj I (w+1) π))
    (hm : w+1 ≤ m) :
    ∃ e : trunc I w ≃+* Level k w,
      e (proj I w π) = level k w X ∧
      e.toRingHom.comp (red I ((Nat.le_succ w).trans hm)) =
        (lower k w).comp (reduction hm s) := by
  obtain ⟨e,he⟩ := descend_equiv (w:=w) hi
    (show principalAdicIdeal (X : k⟦X⟧) = Ideal.span {X} from rfl) s hs.symm
  refine ⟨e,?_,?_⟩
  · exact (he (proj I (w+1) π)).trans (congrArg (lower k w) hs.symm)
  · apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact he (proj I (w+1) x)

#print axioms level_equiv
end NewProof.Temporary
end
