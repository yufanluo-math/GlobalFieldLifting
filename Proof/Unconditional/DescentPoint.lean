module

public import Unconditional.DescentForm
public import Unconditional.ShapiroPair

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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {S : Finset (FinPrime K)} (ns : S.Nonempty) {V : Type} [Fintype V]
    (a : V → Point K) (inj : Function.Injective (fun i => (a i).v))
    (cover : ∀ v, v ∈ S ↔ ∃ i, (a i).v = v)
    (f : V → Gal(AlgebraicClosure K/K)) (l : ∀ i, D (a i) →* (GlobalProof.FF.places K).group S)
    (hl : ∀ i, Continuous (l i))
    (eq : ∀ i x, l i x = (GlobalProof.FF.places K).proj S (f i * x.val * (f i)⁻¹))
    {χ : (GlobalProof.FF.places K).group S →* ℤ_[p]ˣ} (cχ : Continuous χ)
    (hχ : χ.comp ((GlobalProof.FF.places K).proj S) = NewProof.Local.cyclotomic K (AlgebraicClosure K) p)
    {T B : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)} {j : ℕ}
    (e : FiniteDual T B χ j)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "M₀" => actualModel (K:=K) F
local notation "ι₀" => fun i => Normalize.trace M₀ r (Brauer.invariants M₀) (a i) (f i)

omit [Fintype V] in
include eq hχ in
theorem local_twist (i : V) : χ.comp (l i) = (ε).comp (D (a i)).subtype := by
  apply MonoidHom.ext
  intro x
  change χ (l i x) = ε x.val
  rw [eq,← MonoidHom.comp_apply,hχ,map_mul,map_mul,map_inv,
    mul_comm ((ε) (f i)),mul_inv_cancel_right]

include c ns inj cover eq cχ hχ in
theorem curve_pair : ∃ P : Pair l hl T B, Form l hl ι₀ e P := by
  obtain ⟨t,_,ht,ev⟩ := Brauer.restricted_perfect M₀ r c a f l hl
    (local_twist a f l eq hχ) e
  have hz (x : T.H2) (z : B.H0) : t (loc₂ l hl T x) (rest l hl B z) = 0 := by
    obtain ⟨u,rfl⟩ := T.d1.range.mkQ_surjective x
    let w : Reps l hl T := fun v => Brauer.localTwo (l v) (hl v) T u
    refine (ev w (rest l hl B z)).trans ?_
    have R := global_reciprocity F c.ne r S ns V a inj cover f l hl eq χ cχ hχ j (with_fixed cχ e z u)
    refine Eq.trans ?_ R
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((ι₀) i) (funext fun g => funext fun h =>
      (read_value e (u.val (l i g) (l i h)) z.val).symm)
  exact ⟨⟨t,ht,hz⟩,ev⟩

#print axioms curve_pair
end GlobalProof.FF.Descent
end
