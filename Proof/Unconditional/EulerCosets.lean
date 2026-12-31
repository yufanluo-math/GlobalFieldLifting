module

public import Unconditional.EulerQuiet

@[expose] public section


/-!
# Counting cocycles by restriction to a subgroup of bounded index

A crossed homomorphism is determined by its values at coset
representatives and its pullback. When the pullback action is trivial
the latter is an ordinary additive character.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
set_option Elab.async false

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

theorem coset_count (T : NewProof.Selmer.Action ℤ G) (fin : Finite T.M)
    (i : H →* G) (hc : Continuous i) (ht : ∀ h, T.act (i h) = 1)
    {c n : ℕ} (hr : Finite (G ⧸ i.range) ∧ Nat.card (G ⧸ i.range) ≤ c)
    {X : H → Prop} (hx : ∀ h, X h → i h = 1)
    (hb : Finite (Quiet X T.M) ∧ Nat.card (Quiet X T.M) ≤ n) :
    Finite T.cycles ∧ Nat.card T.cycles ≤ (Nat.card T.M)^c * n := by
  let R := G ⧸ i.range
  haveI : Finite R := hr.1
  haveI := hb.1
  have h1 (z : T.cycles) : z.val 1 = 0 := by
    have h := z.property.2 1 1
    rw [one_mul,map_one] at h
    change z.val 1 = z.val 1 + z.val 1 at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  let q (z : T.cycles) : Quiet X T.M := ⟨z.val ∘ i,z.property.1.comp_continuous hc,
    fun g h => by
      dsimp only [Function.comp_apply]
      rw [map_mul,z.property.2,ht]
      rfl,
    fun h he => by rw [Function.comp_apply,hx h he,h1]⟩
  let e (z : T.cycles) : (R → T.M) × Quiet X T.M := (fun r => z.val r.out,q z)
  have hi : Function.Injective e := by
    intro z t he
    apply Subtype.ext
    funext g
    let r : R := QuotientGroup.mk g
    have hm : r.out⁻¹ * g ∈ i.range := QuotientGroup.eq.mp (Quotient.out_eq' r)
    obtain ⟨h,hh⟩ := hm
    have hg : g = r.out * i h := by rw [hh,mul_inv_cancel_left]
    have ha : z.val r.out = t.val r.out := congrFun (congrArg Prod.fst he) r
    have hb : z.val (i h) = t.val (i h) := congrFun (congrArg (fun p => p.2.val) he) h
    rw [hg,z.property.2,t.property.2,ha,hb]
  refine ⟨Finite.of_injective e hi,(Nat.card_le_card_of_injective e hi).trans ?_⟩
  rw [Nat.card_prod,Nat.card_fun]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.card_pos hr.2) hb.2

#print axioms coset_count
end GlobalProof.FF.EulerGrowth
end
