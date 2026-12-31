module

public import Unconditional.DescentForm
public import Unconditional.DescentSeparate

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

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {V : Type} {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
     

variable [Fintype V] [Nonempty V] (inv : ∀ i, (H i → H i → RationalCircle) → RationalCircle)
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ} (cχ : Continuous χ)
    {T B D E : Selmer.Action ℤ Q} (e : FiniteDual T B χ j) (y : B.cycles)

local notation "U₀" => Twist.unit cχ j
local notation "A₀" => Twist.extension cχ e y

omit [IsTopologicalGroup Q] in
theorem unit_kill (j : ℕ) : ∀ x : (Twist.unit cχ j).M, p^j • x = 0 := by
  change ∀ x : ZMod (p^j), p^j • x = 0
  intro x
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem witness [Finite (Tuple₂ l hl U₀)] (d : FiniteDual (U₀) D χ j)
    (a : FiniteDual (A₀) E χ j)
    {P : Pair l hl U₀ D} {R : Pair l hl A₀ E}
    (s : Form l hl inv d P) (t : Form l hl inv a R)
    (diag : Diagonal R) (hy : B.cl y ≠ 0) :
    ∃ (x : (A₀).H2) (u : Reps l hl U₀),
      loc₂ l hl A₀ x = localMap l hl (Twist.incl cχ e y) (classes l hl U₀ u) ∧
      (∑ i, inv i (fun g h => embed (p^j) ((u i).val g h))) ≠ 0 := by
  obtain ⟨b,hb⟩ := root_fixed cχ d
  let ι := Twist.incl cχ e y
  let u := (rest l hl D).comp (tr d a ι).h0.toAddMonoidHom
  have hn : ¬ ∃ z, u z = rest l hl D b := by
    rintro ⟨z,hz⟩
    exact nonlift cχ e y d a b hb hy ⟨z,rest_inj l hl D hz⟩
  obtain ⟨w,hw,ne⟩ := separate P.t P.good u (rest l hl D b) hn
  have vanish (z : E.H0) : R.t (localMap l hl ι w) (rest l hl E z) = 0 := by
    rw [← natural t s ι]
    exact hw z
  obtain ⟨x,hx⟩ := in_image R diag _ vanish
  obtain ⟨z,rfl⟩ := classes_onto l hl U₀ w
  refine ⟨x,z,hx,?_⟩
  have he : P.t (classes l hl U₀ z) (rest l hl D b) =
      ∑ i, inv i (fun g h => embed (p^j) ((z i).val g h)) := by
    rw [s]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (inv i) (funext fun g => funext fun h => hb ((z i).val g h))
  exact he ▸ ne

#print axioms witness
end GlobalProof.FF.Descent
end
