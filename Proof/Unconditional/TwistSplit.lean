module

public import Unconditional.TwistExtension

@[expose] public section


/-!
# Splitting the extension

An equivariant character extending the canonical character of the
cyclotomic submodule determines a primitive of the original one-cocycle.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.Shapiro GlobalProof.FF.Normalize
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2500] Submodule.module

variable {Q : Type} [Group Q] [TopologicalSpace Q]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ} (cχ : Continuous χ)
    {T B : Selmer.Action ℤ Q} (e : FiniteDual T B χ j) (y : B.cycles)
local notation "U" => unit cχ j
local notation "A" => extension cχ e y

theorem split (f : (A).M →+ RationalCircle)
    (hf : ∀ g x, f ((A).act g x) = cycloRep j (χ g) • f x)
    (hι : ∀ u : (U).M, f ((incl cχ e y).map u) = embed (p^j) u) :
    B.cl y = 0 := by
  let d : T.M →+ RationalCircle := AddMonoidHom.mk' (fun x => f (x,0)) (by
    intro x z
    rw [← map_add]
    exact congrArg f (Prod.ext rfl (add_zero _).symm))
  obtain ⟨b,hb⟩ := e.perfect.2 d
  have ev (x : T.M) : e.e.pair x b = f (x,0) := DFunLike.congr_fun hb x
  apply (Submodule.Quotient.mk_eq_zero B.d.range).mpr
  refine ⟨b,Subtype.ext (funext fun g => ?_)⟩
  change B.act g b - b = y.val g
  apply e.perfect.1
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := (T.act g).surjective z
  change e.e.pair (T.act g x) (B.act g b - b) = e.e.pair (T.act g x) (y.val g)
  have act : (A).act g (x,0) = (T.act g x,0) +
      (incl cχ e y).map (Shapiro.value e (T.act g x) (y.val g)) := by
    change (T.act g x,(U).act g 0 + Shapiro.value e (T.act g x) (y.val g)) =
      (T.act g x + 0,0 + Shapiro.value e (T.act g x) (y.val g))
    rw [map_zero,add_zero]
  have h := hf g (x,0)
  rw [act,map_add,hι,read_value,← ev,← ev,← e.twist] at h
  rw [map_sub,← h,add_sub_cancel_left]

#print axioms split
end GlobalProof.FF.Twist
end
