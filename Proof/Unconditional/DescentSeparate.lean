module

public import Unconditional.DescentCharacter
public import Unconditional.TwistSplit

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
open GlobalProof.FF.Shapiro LiftingAudit.FiniteSelmerExactCount
attribute [local instance 2500] Submodule.module
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open NewProof.Selmer.Standard.Compact

theorem separate {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Finite X] (P : X →+ Char Y) (h : Function.Bijective P.flip)
    (u : Z →+ Y) (b : Y) (hn : ¬ ∃ z, u z = b) :
    ∃ x, (∀ z, P x (u z) = 0) ∧ P x b ≠ 0 := by
  haveI := char_finite X
  haveI := Finite.of_injective _ h.1
  by_contra h0
  apply hn
  apply mem_range
  intro φ hφ
  obtain ⟨x,rfl⟩ := (left_perfect P h).2 φ
  exact by_contra fun hx => h0 ⟨x,hφ,hx⟩

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ} (cχ : Continuous χ)
    {T B D E : Selmer.Action ℤ Q} (e : FiniteDual T B χ j) (y : B.cycles)
local notation "U₀" => Twist.unit cχ j
local notation "A₀" => Twist.extension cχ e y

omit [IsTopologicalGroup Q] in
theorem root_fixed (d : FiniteDual (U₀) D χ j) :
    ∃ b : D.H0, ∀ u : (U₀).M, d.e.pair u b.val = embed (p^j) u := by
  obtain ⟨b,hb⟩ := d.perfect.2 (embed (p^j))
  have he (u : (U₀).M) : d.e.pair u b = embed (p^j) u := DFunLike.congr_fun hb u
  refine ⟨⟨b,(D.invariant_iff _).mpr ?_⟩,he⟩
  intro g
  apply d.perfect.1
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := ((U₀).act g).surjective x
  change d.e.pair ((U₀).act g x) (D.act g b) = d.e.pair ((U₀).act g x) b
  rw [d.twist,he,he]
  exact (Unified.embed_twist (χ g) x).symm

omit [IsTopologicalGroup Q] in
theorem nonlift (d : FiniteDual (U₀) D χ j) (a : FiniteDual (A₀) E χ j)
    (b : D.H0) (hb : ∀ u : (U₀).M, d.e.pair u b.val = embed (p^j) u)
    (hy : B.cl y ≠ 0) :
    ¬ ∃ z, (tr d a (Twist.incl cχ e y)).h0 z = b := by
  rintro ⟨z,rfl⟩
  apply hy
  refine Twist.split cχ e y (a.e.pair.flip z.val) ?_ ?_
  · intro g x
    have h := a.twist g x z.val
    rw [(E.invariant_iff _).mp z.property] at h
    exact h
  · intro u
    exact (tr_ev d a (Twist.incl cχ e y) u z.val).symm.trans (hb u)

#print axioms separate
#print axioms nonlift
#check Unified.embed_twist
end GlobalProof.FF.Descent
end
