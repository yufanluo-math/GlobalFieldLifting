module

public import Unconditional.GlobalShift
public import Unconditional.EulerGrowth

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {R : Type} [CommRing R]

/-- Representatives for H\G, allowing a separate group H isomorphic to
the stabilizer. The distinguished representative is one. -/
structure Cosets (G H : Type) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] where
  X : Type
  fin : Finite X
  o : X
  i : H →* G
  ci : Continuous i
  inj : Function.Injective i
  r : X → G
  ro : r o = 1
  q : G → X
  qr : ∀ x, q (r x) = x
  lc : IsLocallyConstant q
  fibers : ∀ a b, q a = q b ↔ ∃ h, i h * b = a
  u : X → G → H
  cu : ∀ x, Continuous (u x)
  eq : ∀ x g, i (u x g) * r (q (r x * g)) = r x * g

namespace Cosets
variable (W : Cosets G H)
def shift (g : G) (x : W.X) := W.q (W.r x * g)

theorem stable {a b : G} (h : W.q a = W.q b) (g : G) :
    W.q (a*g) = W.q (b*g) := by
  obtain ⟨t,ht⟩ := (W.fibers a b).mp h
  exact (W.fibers _ _).mpr ⟨t,by rw [← mul_assoc,ht]⟩

theorem shift_q (g a : G) : W.shift g (W.q a) = W.q (a*g) :=
  W.stable (W.qr (W.q a)) g

theorem sh_one (x) : W.shift 1 x = x := by rw [shift,mul_one,W.qr]
theorem sh_mul (g h x) : W.shift h (W.shift g x) = W.shift (g*h) x := by
  change W.shift h (W.q (W.r x * g)) = W.q (W.r x * (g*h))
  rw [W.shift_q,mul_assoc]

theorem sh_r (x) : W.shift (W.r x) W.o = x := by rw [shift,W.ro,one_mul,W.qr]
theorem sh_i (h) : W.shift (W.i h) W.o = W.o := by
  rw [shift,W.ro,one_mul,← W.qr W.o]
  exact (W.fibers _ _).mpr ⟨h,by rw [W.ro,mul_one]⟩
theorem rule (x g) : W.i (W.u x g) * W.r (W.shift g x) = W.r x * g := W.eq x g
theorem u_one (x) : W.u x 1 = 1 := by
  apply W.inj
  apply mul_right_cancel (b:=W.r x)
  have h := W.rule x 1
  rw [W.sh_one,mul_one] at h
  rw [h,map_one,one_mul]
theorem u_i (h) : W.u W.o (W.i h) = h := by
  apply W.inj
  have a := W.rule W.o (W.i h)
  rwa [W.sh_i,W.ro,mul_one,one_mul] at a
theorem u_r (x) : W.u W.o (W.r x) = 1 := by
  apply W.inj
  apply mul_right_cancel (b:=W.r x)
  have a := W.rule W.o (W.r x)
  rw [W.sh_r,W.ro,one_mul] at a
  rw [a,map_one,one_mul]
theorem u_mul (x g h) : W.u x (g*h) = W.u x g * W.u (W.shift g x) h := by
  apply W.inj
  apply mul_right_cancel (b:=W.r (W.shift (g*h) x))
  rw [W.rule,map_mul,← W.sh_mul,mul_assoc (W.i _),W.rule,← mul_assoc (W.i _),W.rule,mul_assoc]
theorem lc_shift [IsTopologicalGroup G] (x) : IsLocallyConstant (fun g => W.shift g x) :=
  W.lc.comp_continuous (continuous_const.mul continuous_id)

end Cosets
end GlobalProof.FF.Shapiro
end
