module

public import Unconditional.EulerKummerClasses
public import Unconditional.ShapiroFixed

@[expose] public section


/-!
# Passing from scalar to arbitrary finite primary targets

An additive character on G required to vanish on a set X is filtered
by successive quotients of the target. Each fibre over the characters
of a quotient injects, by subtraction, into the characters of its kernel.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {G : Type} [Group G] [TopologicalSpace G] {X : G → Prop}
    {M N : Type} [AddCommGroup M] [AddCommGroup N] {p j n : ℕ}

abbrev Quiet (X : G → Prop) (M : Type) [AddCommGroup M] :=
  {f : G → M // IsLocallyConstant f ∧ (∀ g h, f (g*h) = f g + f h) ∧ ∀ g, X g → f g = 0}

def Quiet.map (f : M →+ N) (z : Quiet X M) : Quiet X N :=
  ⟨fun g => f (z.val g),z.property.1.comp f,
    fun g h => by dsimp only; rw [z.property.2.1,map_add],
    fun g hg => by dsimp only; rw [z.property.2.2 g hg,map_zero]⟩

theorem quiet_fibre (i : N →+ M) (hi : Function.Injective i)
    (b : Quiet X (M ⧸ i.range))
    (hb : Finite (Quiet X N) ∧ Nat.card (Quiet X N) ≤ n) :
    let q : Quiet X M → Quiet X (M ⧸ i.range) := Quiet.map (QuotientAddGroup.mk' i.range)
    Finite {z // q z = b} ∧ Nat.card {z // q z = b} ≤ n := by
  intro q
  let R := {z // q z = b}
  rcases isEmpty_or_nonempty R with h | hw
  · exact bounded_empty _
  let w := Classical.choice hw
  let d (z : R) (g : G) := Function.invFun i (z.val.val g - w.val.val g)
  have he (z : R) (g : G) : i (d z g) = z.val.val g - w.val.val g := by
    apply Function.invFun_eq
    change z.val.val g - w.val.val g ∈ i.range
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' i.range (z.val.val g - w.val.val g) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun v : Quiet X (M ⧸ i.range) => v.val g)
      (z.property.trans w.property.symm)
  have hd (z : R) : IsLocallyConstant (d z) :=
    (z.val.property.1.sub w.val.property.1).comp (Function.invFun i)
  have hadd (z : R) (g h : G) : d z (g*h) = d z g + d z h := by
    apply hi
    rw [map_add,he,he,he,z.val.property.2.1,w.val.property.2.1]
    abel
  have hkill (z : R) (g : G) (hg : X g) : d z g = 0 := by
    apply hi
    rw [he,z.val.property.2.2 g hg,w.val.property.2.2 g hg,sub_self,map_zero]
  let u (z : R) : Quiet X N := ⟨d z,hd z,hadd z,hkill z⟩
  have hu : Function.Injective u := by
    intro z t h
    apply Subtype.ext
    apply Subtype.ext
    funext g
    have e : i (d z g) = i (d t g) := congrArg (fun v : Quiet X N => i (v.val g)) h
    rw [he,he] at e
    exact sub_left_inj.mp e
  haveI := hb.1
  exact ⟨Finite.of_injective u hu,(Nat.card_le_card_of_injective u hu).trans hb.2⟩

theorem quiet_count_aux [Fact p.Prime]
    (hs : Finite (Quiet X (ZMod p)) ∧ Nat.card (Quiet X (ZMod p)) ≤ n)
    (hn : 0 < n) (m : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Finite M], Nat.card M ≤ m →
      (∀ x : M, p^j • x = 0) →
      Finite (Quiet X M) ∧ Nat.card (Quiet X M) ≤ n^m := by
  induction m with
  | zero =>
    intro M _ _ h _
    exact False.elim ((Nat.card_pos (α:=M)).not_ge h)
  | succ m ih =>
    intro M _ _ h hk
    rcases subsingleton_or_nontrivial M with hsub | hnon
    · haveI : Subsingleton M := hsub
      haveI : Subsingleton (Quiet X M) := inferInstanceAs (Subsingleton (Subtype _))
      have ht : Nat.card (Quiet X M) ≤ 1 := by
        simpa using Nat.card_le_card_of_injective (fun _ : Quiet X M => ())
          (fun _ _ _ => Subsingleton.elim _ _)
      exact ⟨inferInstance,ht.trans (Nat.one_le_pow _ _ hn)⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    obtain ⟨a,ha,ha'⟩ := Shapiro.element_order hx (hk x)
    let i : ZMod p →+ M := Shapiro.cyclicMap (p^a • x) ha'
    have hi : Function.Injective i := Shapiro.cyclic_inj _ ha' ha
    let Q := M ⧸ i.range
    have hi' : Nat.card i.range = p :=
      (Nat.card_congr (Equiv.ofInjective i hi)).symm.trans (Nat.card_zmod p)
    have hQ : Nat.card Q ≤ m := by
      have hc : Nat.card M = Nat.card Q * p := by
        rw [i.range.card_eq_card_quotient_mul_card_addSubgroup,hi']
      have ht : Nat.card Q * 1 < Nat.card Q * p :=
        Nat.mul_lt_mul_of_pos_left (Fact.out : p.Prime).one_lt Nat.card_pos
      omega
    have hkill (v : Q) : p^j • v = 0 := by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective i.range v
      rw [← map_nsmul,hk,map_zero]
    obtain ⟨hf,hb⟩ := ih Q hQ hkill
    rw [pow_succ]
    exact bounded_mono (bounded_fibres (Quiet.map (X:=X) (QuotientAddGroup.mk' i.range))
      (n:=n) (fun b => quiet_fibre i hi b hs)) (Nat.mul_le_mul_right n hb)

theorem quiet_count [Fact p.Prime] [Finite M]
    (hs : Finite (Quiet X (ZMod p)) ∧ Nat.card (Quiet X (ZMod p)) ≤ n)
    (hn : 0 < n) (hk : ∀ x : M, p^j • x = 0) :
    Finite (Quiet X M) ∧ Nat.card (Quiet X M) ≤ n^(Nat.card M) :=
  quiet_count_aux hs hn _ M le_rfl hk

#print axioms quiet_count
end GlobalProof.FF.EulerGrowth
end
