module

public import Unconditional.EulerJordanExact

@[expose] public section


/-!
# Recovering a crossed homomorphism from one coordinate

It suffices to know the value on a lift of the cyclic generator and
the first coordinate of the restriction to the kernel. Conjugation
by that lift recovers the other coordinates successively.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer
set_option maxRecDepth 11000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {N : ℕ} [NeZero N] (q : G →* Multiplicative (ZMod N))
    {σ : G} (hσ : (q σ).toAdd = 1)

theorem cocycle_conj {B : Action R G} {z : B.cycles} (hz : z.val σ = 0) (g : G) :
    z.val (σ*g*σ⁻¹) = B.act σ (z.val g) := by
  have he := z.property.2 (σ*g*σ⁻¹) σ
  rw [inv_mul_cancel_right,hz,map_zero,add_zero,z.property.2,hz,zero_add] at he
  exact he.symm

theorem cocycle_pow {B : Action R G} {z : B.cycles} (hz : z.val σ = 0) (k : ℕ) :
    z.val (σ^k) = 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    have he := z.property.2 1 σ
    rwa [one_mul,hz,map_zero,add_zero,eq_comm] at he
  | succ k ih =>
    rw [pow_succ,z.property.2,hz,map_zero,add_zero,ih]

include hσ in
omit [TopologicalSpace G] in
theorem generator_power (g : G) : q (σ^(q g).toAdd.val) = q g := by
  apply Multiplicative.toAdd.injective
  rw [map_pow,toAdd_pow,hσ,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

include hσ in
theorem cycle_ext {B : Action R G} {z : B.cycles} (hz : z.val σ = 0)
    (h0 : ∀ g ∈ q.ker, z.val g = 0) : z = 0 := by
  apply Subtype.ext
  funext g
  let t := σ^(q g).toAdd.val
  have h : g*t⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,generator_power q hσ,mul_inv_cancel]
  have eq := z.property.2 (g*t⁻¹) t
  rw [inv_mul_cancel_right,h0 _ h,show z.val t = 0 from cocycle_pow hz _,map_zero,zero_add] at eq
  exact eq

variable (T : Action R G) (hq : IsLocallyConstant q) {n : ℕ}
    (per : block R T.M (n+1) ^ N = 1)

local notation "B" => layer T q hq per
local notation "H" => T.restrict q.ker.subtype continuous_subtype_val

def first (z : (layer T q hq per).cycles) :
    (T.restrict q.ker.subtype continuous_subtype_val).cycles := by
  refine ⟨fun g => z.val g.val 0,?_,?_⟩
  · exact (z.property.1.comp_continuous continuous_subtype_val).comp
      (fun x : Fin (n+1) → T.M => x 0)
  · intro g h
    change z.val (g.val*h.val) 0 = z.val g.val 0 + T.act g.val (z.val h.val 0)
    rw [z.property.2]
    exact congrArg (z.val g.val 0 + ·) (layer_ker T q hq per g.property (z.val h.val) 0)

def record (σ : G) : (B).cycles →+ (B).M × (H).cycles :=
  AddMonoidHom.mk' (fun z => (z.val σ,first q T hq per z))
    (by intro z w; exact Prod.ext rfl (Subtype.ext rfl))

theorem shift_succ (x : Fin (n+1) → T.M) (i : Fin n) :
    shift R T.M (n+1) x i.castSucc = x i.succ := by
  rw [shift_apply,dif_pos (by simp [i.isLt])]
  rfl

include hσ in
theorem coords (z : (B).cycles) (hz : z.val σ = 0) (h0 : first q T hq per z = 0)
    (i : Fin (n+1)) (g : G) (hg : g ∈ q.ker) : z.val g i = 0 := by
  induction i using Fin.induction generalizing g with
  | zero => exact congrFun (congrArg Subtype.val h0) ⟨g,hg⟩
  | succ i ih =>
    have hc : σ*g*σ⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_mul,MonoidHom.mem_ker.mp hg,mul_one,map_inv,mul_inv_cancel]
    have he := ih _ hc
    rw [cocycle_conj hz] at he
    have e := layer_generator T q hq per hσ (z.val g) i.castSucc
    have ht : T.act σ (shift R T.M (n+1) (z.val g) i.castSucc + z.val g i.castSucc) =
        T.act σ 0 := e.symm.trans (he.trans (map_zero _).symm)
    have h := (T.act σ).injective ht
    rw [ih g hg,add_zero] at h
    exact (shift_succ T (z.val g) i).symm.trans h

include hσ in
theorem record_inj : Function.Injective (record q T hq per σ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hw : z.val σ = 0 := congrArg Prod.fst hz
  have h0 : first q T hq per z = 0 := congrArg Prod.snd hz
  apply cycle_ext q hσ hw
  intro g hg
  exact funext fun i => coords q hσ T hq per z hw h0 i g hg

include hσ in
theorem card_record (fm : Finite T.M) (fh : Finite (H).cycles) :
    Nat.card (B).cycles ≤ Nat.card (B).M * Nat.card (H).cycles := by
  haveI : Finite (B).M := show Finite (Fin (n+1) → T.M) from inferInstance
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (record_inj q hσ T hq per)

#print axioms card_record
end GlobalProof.FF.EulerGrowth
end
