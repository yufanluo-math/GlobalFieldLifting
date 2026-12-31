module

public import Unconditional.GlobalOrbit
public import Unconditional.GlobalTranspose

@[expose] public section


/-!
# A common finite embedding for a family of local groups

At every local group we only require one element having cyclotomic
image of infinite order. Pass to powers fixing the coefficients and
the pʲ-th roots, then use finite quotients where the translation has
order divisible by pʲ. The same embedding works at all the primes.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 190000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} {A B D E : Selmer.Action ℤ G}

omit [IsTopologicalGroup G] in
theorem tr_inv_zero (a : FiniteDual A D ε j) (b : FiniteDual B E ε j) (i : A.Hom B)
    (eff : ∀ x : A.M, ∃ g : G, digits j ε g = 1 ∧ ∃ y : B.M, B.act g y - y = i.map x)
    (z : E.H0) : (tr a b i).h0 z = 0 := by
  apply Subtype.ext
  apply a.perfect.1
  apply AddMonoidHom.ext
  intro x
  obtain ⟨g,hg,y,hy⟩ := eff x
  change a.e.pair x ((tr a b i).map z.val) = a.e.pair x 0
  rw [tr_ev,← hy,map_sub,AddMonoidHom.sub_apply,map_zero]
  have he : b.e.pair (B.act g y) z.val =
      cycloRep j (ε g) • b.e.pair y z.val := by
    simpa only [(E.invariant_iff z.val).mp z.property g] using b.twist g y z.val
  have hd : cycloRep j (ε g) = cycloRep j (1 : ℤ_[p]ˣ) := by
    unfold cycloRep
    apply congrArg ZMod.val
    rw [Units.val_one,map_one]
    exact congrArg Units.val hg
  rw [he,hd,scalar_one (by rw [← map_nsmul,b.torsionD,map_zero]),sub_self]

variable {V : Type} {L : V → Type} [∀ v, Group (L v)] (l : ∀ v, L v →* G)

def LargeCharacter (l : ∀ v, L v →* G) (ε : G →* ℤ_[p]ˣ) : Prop :=
  ∀ v, ∃ g : L v, ∀ n : ℕ, 0 < n → ε (l v g) ^ n ≠ 1

def Effaces (l : ∀ v, L v →* G) (ε : G →* ℤ_[p]ˣ) (j : ℕ) (i : A.Hom B) : Prop :=
  ∀ v (x : A.M), ∃ g : L v, digits j ε (l v g) = 1 ∧
    ∃ y : B.M, B.act (l v g) y - y = i.map x

variable (A) [Finite A.M]

omit [IsTopologicalGroup G] in
theorem prepare (large : LargeCharacter l ε) (j : ℕ) (v : V) :
    ∃ g : L v, A.act (l v g) = 1 ∧ digits j ε (l v g) = 1 ∧
      ∃ m : ℕ, p^j ∣ orderOf (digits m ε (l v g)) := by
  haveI : Finite (A.M ≃ₗ[ℤ] A.M) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨g,hg⟩ := large v
  let n := orderOf (A.act (l v g)) * orderOf (digits j ε (l v g))
  have pos : 0 < n := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  refine ⟨g ^ n,?_,?_,long_digit ε _ ?_ j⟩
  · rw [map_pow,map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _)
  · rw [map_pow,map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_left _ _)
  · intro a ha
    rw [map_pow,map_pow,← pow_mul]
    exact hg _ (Nat.mul_pos pos ha)

variable [CompactSpace G] [Finite V]

omit [IsTopologicalGroup G] in
theorem cyclo_window (m : V → ℕ) (hc : Continuous ε) :
    ∃ W : Window G, (∀ g x, A.act (W.pick (W.point g)) x = A.act g x) ∧
      ∀ g v, digits (m v) ε (W.pick (W.point g)) = digits (m v) ε g := by
  let f := A.act.prod (MonoidHom.pi (fun v => digits (m v) ε))
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have h₁ : ∀ᶠ y in nhds g, ∀ x : A.M, A.act y x = A.act g x :=
      Filter.eventually_all.mpr fun x => (A.lc x).eventually_eq g
    have h₂ : ∀ᶠ y in nhds g, ∀ v : V, digits (m v) ε y = digits (m v) ε g :=
      Filter.eventually_all.mpr fun v => (ff_digits_lc hc (m v)).eventually_eq g
    filter_upwards [h₁,h₂] with y h k
    exact Prod.ext (LinearEquiv.ext h) (funext k)
  let point := Set.rangeFactorization f
  have ps : Function.Surjective point := Set.rangeFactorization_surjective
  choose pick sec using ps
  have lp : IsLocallyConstant point := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact (hf.eventually_eq g).mono (fun _ hx => Subtype.ext hx)
  have st : ∀ a b g, point a = point b → point (a*g) = point (b*g) := by
    intro a b g e
    have eq : f a = f b := congrArg Subtype.val e
    exact Subtype.ext (show f (a*g) = f (b*g) by rw [map_mul,map_mul,eq])
  have agree (g : G) : f (pick (point g)) = f g := congrArg Subtype.val (sec _)
  exact ⟨⟨_,hf.range_finite.to_subtype,point,pick,sec,lp,st⟩,
    fun g x => DFunLike.congr_fun (congrArg Prod.fst (agree g)) x,
    fun g v => congrFun (congrArg Prod.snd (agree g)) v⟩

theorem cyclo_efface (hc : Continuous ε) (large : LargeCharacter l ε)
    (hk : ∀ a : A.M, p^j • a = 0) :
    ∃ (B : Selmer.Action ℤ G) (i : A.Hom B), Finite B.M ∧
      (∀ b : B.M, p^j • b = 0) ∧ Function.Injective i.map ∧ Effaces l ε j i := by
  choose g hg hj m hm using prepare A l large j
  obtain ⟨W,u,hu⟩ := cyclo_window A m hc
  let i := W.embed u
  refine ⟨W.induced A,i,W.inducedFinite A,W.kill_induced A _ hk,W.embed_inj u,?_⟩
  intro v x
  let a := l v (g v)
  let θ := digits (m v) ε
  obtain ⟨t,ht⟩ := orbit_diff (θ a) (hm v)
  let f (y : W.X) := -(t (θ (W.pick y)) • A.act (W.pick y) x)
  refine ⟨g v,hj v,f,?_⟩
  funext y
  change -(t (θ (W.pick (W.point (W.pick y * a)))) •
    A.act (W.pick (W.point (W.pick y * a))) x) -
    (-(t (θ (W.pick y)) • A.act (W.pick y) x)) = A.act (W.pick y) x
  have he : θ (W.pick (W.point (W.pick y * a))) = θ (W.pick y * a) := hu _ v
  have ha : A.act a = 1 := hg v
  rw [he,u,map_mul,map_mul,ha,mul_one]
  exact ht _ _ (hk _) _

#print axioms cyclo_efface
end GlobalProof.FF.GlobalLong
end
