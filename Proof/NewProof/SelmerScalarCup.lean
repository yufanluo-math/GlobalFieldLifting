module

public import NewProof.MovingNumberCancel
public import NewProof.SelmerFiniteDual
public import NewProof.SelmerEulerTwo

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reading a p-primary scalar cup in ℚ/ℤ as an ordinary cyclic coefficient

All widths use the same scalar target. Each continuous cup killed by
m has a unique expression in the embedded copy of ℤ/m.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open NewProof.Moving.Number
set_option maxRecDepth 6500
set_option maxHeartbeats 290000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {T D : Action R G} {p m j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}


theorem embed_range [NeZero m] {x : RationalCircle} (h : m • x = 0) :
    ∃ a : ZMod m, embed m a = x := by
  obtain ⟨i,hi,e⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp h
  refine ⟨(i:ZMod m),?_⟩
  rw [← Int.cast_natCast,embed,ZMod.lift_coe]
  change (i : ℤ) • ((1 / (m:ℚ) : ℚ) : RationalCircle) = x
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast,← mul_div_assoc,mul_one]
  rwa [mul_one] at e

theorem embed_mul [NeZero m] (a b : ZMod m) :
    embed m (a*b) = a.val • embed m b := by
  rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

def digits (j : ℕ) (ε : G →* ℤ_[p]ˣ) : G →* (ZMod (p^j))ˣ :=
  (Units.map (PadicInt.toZModPow j).toMonoidHom).comp ε

def cup (e : FiniteDual T D ε j) (x : T.cycles) (y : D.cycles) (g h : G) : RationalCircle :=
  e.e.pair (x.val g) (D.act g (y.val h))

variable (e : FiniteDual T D ε j) (x : T.cycles) (y : D.cycles)

theorem cup_lc : IsLocallyConstant (Function.uncurry (cup e x y)) :=
  ((x.property.1.comp_continuous continuous_fst).prodMk (D.lc_action continuous_fst
    (y.property.1.comp_continuous continuous_snd))).comp (fun z => e.e.pair z.1 z.2)

theorem cup_killed (g h : G) : p^j • cup e x y g h = 0 := by
  rw [cup,← AddMonoidHom.smul_apply,← map_nsmul,e.torsionT,map_zero]
  rfl

theorem cup_closed (g h k : G) :
    cup e x y g h + cup e x y (g*h) k =
    cycloRep j (ε g) • cup e x y h k + cup e x y g (h*k) := by
  unfold cup
  rw [x.property.2,y.property.2,map_mul,LinearEquiv.mul_apply,
    map_add,AddMonoidHom.add_apply,map_add,map_add,e.twist]
  abel

theorem cup_mod :
    ∃ c : G → G → ZMod (p^j), IsLocallyConstant (Function.uncurry c) ∧
      (∀ g h, embed (p^j) (c g h) = cup e x y g h) := by
  let f := Function.invFun (embed (p^j))
  refine ⟨fun g h => f (cup e x y g h),(cup_lc e x y).comp f,fun g h => ?_⟩
  exact Function.invFun_eq (embed_range (cup_killed e x y g h))

#print axioms cup_closed
end NewProof.Selmer.Standard
