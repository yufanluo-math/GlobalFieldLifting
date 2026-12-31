module

public import Unconditional.ShapiroFixed
public import NewProof.SelmerEulerSequence

@[expose] public section


/-!
# Characters of the permutation module

A character is determined by its restrictions to the individual
coordinates. Invariant elements of a Cartier dual have the same
determination property using only one coordinate in each local orbit.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Shapiro
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 11500
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {G H U : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup G]
    (W : Cosets G H) {p : ℕ} [Fact p.Prime]
local notation "P" => Shapiro.Cosets.ind W (Shapiro.trivial H p)

def component {X : Type} (f : Char (X → ZMod p)) (x : X) : Char (ZMod p) :=
  AddMonoidHom.mk' (fun y => f (Pi.single x y))
    (fun _ _ => by rw [Pi.single_add,map_add])

theorem component_ext {X : Type} [Finite X] (f g : Char (X → ZMod p))
    (h : ∀ x, component f x = component g x) : f = g := by
  letI := Fintype.ofFinite X
  apply AddMonoidHom.ext
  intro z
  have eq : (∑ x, f (Pi.single x (z x))) = ∑ x, g (Pi.single x (z x)) :=
    Finset.sum_congr rfl (fun x _ => DFunLike.congr_fun (h x) (z x))
  rwa [← map_sum,← map_sum,Finset.univ_sum_single] at eq

variable (l : U →* G) (hl : Continuous l)
    {ε : U →* ℤ_[p]ˣ} {B : Selmer.Action ℤ U}

theorem move_single (g : G) (x : W.X) (y : ZMod p) :
    (P).act g⁻¹ (Pi.single x y) = Pi.single (W.shift g x) y := by
  funext z
  change (Pi.single x y : W.X → ZMod p) (W.shift g⁻¹ z) =
    (Pi.single (W.shift g x) y : W.X → ZMod p) z
  have eq : W.shift g⁻¹ z = x ↔ z = W.shift g x := by
    constructor
    · intro he
      rw [← he,W.sh_mul,inv_mul_cancel,W.sh_one]
    rintro rfl
    rw [W.sh_mul,mul_inv_cancel,W.sh_one]
  simp only [Pi.single_apply,eq]

def weights (e : FiniteDual ((P).restrict l hl) B ε 1) (v : B.H0) (x : W.X) : Char (ZMod p) :=
  component (X := W.X) (p := p) (e.e.pair.flip v.val) x


theorem weights_ext (e : FiniteDual ((P).restrict l hl) B ε 1) (v v' : B.H0) (h : ∀ x, weights (p := p) W l hl e v x = weights (p := p) W l hl e v' x) :
    v = v' := by
  haveI := W.fin
  exact Subtype.ext (e.perfect.1 (component_ext (p := p) (X := W.X) _ _ h))

theorem propagate (e : FiniteDual ((P).restrict l hl) B ε 1) (v v' : B.H0) (x : W.X)
    (h : weights (p := p) W l hl e v x = weights (p := p) W l hl e v' x) (g : U) :
    weights (p := p) W l hl e v (W.shift (l g) x) = weights (p := p) W l hl e v' (W.shift (l g) x) := by
  have move (y : ZMod p) (t : B.H0) :
      weights (p := p) W l hl e t (W.shift (l g) x) y =
        cycloRep 1 (ε g⁻¹) • weights (p := p) W l hl e t x y := by
    have he := e.twist g⁻¹ (Pi.single x y) t.val
    rw [(B.invariant_iff t.val).mp t.property] at he
    change e.e.pair ((P).act (l g⁻¹) (Pi.single x y)) t.val = _ at he
    rw [map_inv,move_single (p := p)] at he
    exact he
  exact AddMonoidHom.ext fun y => by rw [move,move,h]

#print axioms weights_ext
#print axioms propagate
end GlobalProof.FF.Extension
end
