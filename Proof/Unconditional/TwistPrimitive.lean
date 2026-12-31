module

public import Unconditional.DescentExact

@[expose] public section


/-!
# Representatives of local splittings

Equality of two second cohomology classes gives a locally constant
one-cochain relating the actual cocycles. Our sign convention is that
the differential of this cochain is added to the restricted cocycle.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.GlobalLong
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 145000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {Q H : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {R : Type} [CommRing R]
    {A U : Selmer.Action R Q} (t : U.Hom A) (l : H →* Q) (hl : Continuous l)

theorem local_primitive (z : A.Z2) (u : (U.restrict l hl).Z2)
    (h : A.res2 l hl (A.d1.range.mkQ z) =
      h2 (t.localize l hl) ((U.restrict l hl).d1.range.mkQ u)) :
    ∃ b : H → A.M, IsLocallyConstant b ∧ ∀ g k, z.val (l g) (l k) +
      (A.act (l g) (b k) - b (g*k) + b g) = t.map (u.val g k) := by
  let B := A.restrict l hl
  let w : B.Z2 := ⟨fun g k => z.val (l g) (l k),
    z.property.1.comp_continuous (hl.prodMap hl),by
      intro a b c
      dsimp only
      rw [map_mul,map_mul]
      exact z.property.2 _ _ _⟩
  let v := z2 (t.localize l hl) u
  have hv : B.d1.range.mkQ (v - w) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact h.symm
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero B.d1.range).mp hv
  have eq : w + B.d1 b = v := by rw [hb]; abel
  exact ⟨b.val,b.property,fun g k => congrFun (congrFun (congrArg Subtype.val eq) g) k⟩

#print axioms local_primitive
end GlobalProof.FF.Twist
end
