module

public import Unconditional.BrauerCupData

@[expose] public section


/-! The four pointwise identities for the coboundaries in the compact
cup. The two local signs are those in Lim's shifted cone. -/
noncomputable section
namespace GlobalProof.FF.Brauer.Cup
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
set_option Elab.async false
set_option maxRecDepth 8100
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 105000

variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {T B : Action R Q} (e : FiniteDual T B ε j)

theorem scalar_read (x : T.M) (y : B.M) :
    embed (p^j) (Unified.digit (p^j) (e.e.pair x y)) = e.e.pair x y :=
  Unified.embed_digit (by rw [← map_nsmul,e.torsionD,map_zero])

def coeff : T.M →+ B.M →+ ZMod (p^j) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => Unified.digit (p^j) (e.e.pair x y))
    (by
      intro y z
      apply embed_inj (p^j)
      rw [map_add (embed (p^j)),scalar_read,scalar_read,scalar_read,map_add])) (by
        intro x y
        apply AddMonoidHom.ext
        intro z
        apply embed_inj (p^j)
        rw [AddMonoidHom.add_apply,AddMonoidHom.mk'_apply,AddMonoidHom.mk'_apply,
          AddMonoidHom.mk'_apply,map_add (embed (p^j)),scalar_read,scalar_read,scalar_read,map_add,
          AddMonoidHom.add_apply])

local notation "P" => coeff e
theorem coeff_read (x : T.M) (y : B.M) : embed (p^j) (P x y) = e.e.pair x y := scalar_read e x y

theorem twist (g : Q) (x : T.M) (y : B.M) :
    PadicInt.toZModPow j (ε g).val * (P x y) = P (T.act g x) (B.act g y) := by
  apply embed_inj (p^j)
  rw [Unified.embed_twist,coeff_read,coeff_read,e.twist]

theorem global_left (u : Q → T.M) (y : B.cycles) (g h k : Q) :
    PadicInt.toZModPow j (ε g).val * P (u h) (B.act h (y.val k)) -
      P (u (g*h)) (B.act (g*h) (y.val k)) +
      P (u g) (B.act g (y.val (h*k))) -
      P (u g) (B.act g (y.val h)) =
    P (T.act g (u h) - u (g*h) + u g) (B.act (g*h) (y.val k)) := by
  rw [twist,y.property.2]
  simp only [map_mul,LinearEquiv.mul_apply,map_sub,map_add,AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply]
  abel

theorem local_left (v x : T.M) (y : B.cycles) (g h : Q) :
    -P x (B.act g (y.val h)) -
      (PadicInt.toZModPow j (ε g).val * P v (y.val h) - P v (y.val (g*h)) + P v (y.val g)) =
    P (-x - (T.act g v - v)) (B.act g (y.val h)) := by
  rw [twist,y.property.2]
  simp only [map_sub,map_add,map_neg,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply]
  abel

theorem global_right (z : T.Z2) (b : B.M) (g h k : Q) :
    PadicInt.toZModPow j (ε g).val * P (z.val h k) (B.act (h*k) b) -
      P (z.val (g*h) k) (B.act (g*h*k) b) +
      P (z.val g (h*k)) (B.act (g*(h*k)) b) -
      P (z.val g h) (B.act (g*h) b) =
    P (z.val g h) (B.act (g*h) (B.act k b - b)) := by
  rw [twist,eq_sub_of_add_eq (z.property.2 g h k).symm]
  simp only [map_mul,LinearEquiv.mul_apply,map_sub,map_add,AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply]
  abel

theorem local_right (z u v w : T.M) (b : B.M) (g h : Q)
    (hz : z + (T.act g v - w + u) = 0) :
    -P z (B.act (g*h) b) -
      (PadicInt.toZModPow j (ε g).val * P v (B.act h b) - P w (B.act (g*h) b) + P u (B.act g b)) =
    P u (B.act g (B.act h b - b)) := by
  rw [twist,eq_neg_of_add_eq_zero_left hz]
  simp only [map_mul,LinearEquiv.mul_apply,map_neg,map_sub,map_add,
    AddMonoidHom.add_apply,AddMonoidHom.neg_apply,AddMonoidHom.sub_apply]
  abel

#print axioms global_left
#print axioms global_right
#print axioms local_left
#print axioms local_right
end GlobalProof.FF.Brauer.Cup
end
