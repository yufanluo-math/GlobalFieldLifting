module

public import Unconditional.BrauerCharacterLift
public import Unconditional.BrauerCupData

@[expose] public section


/-! A character on local terms defines a trace on compact H³ as soon
as it annihilates local boundaries and the diagonal global classes. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 9400
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

theorem corrected_character {A B X Y : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup X] [AddCommGroup Y] (d : A →+ B) (q : B →+ X)
    (hq : Function.Surjective q) (ex : ∀ z, q z = 0 → ∃ a, d a = z) (global : B →+ Y)
    (localValue : B →+ RationalCircle)
    (h : ∀ a, global (d a) = 0 → localValue (d a) = 0) :
    ∃ tr : X →+ RationalCircle, ∀ z, global z = 0 → tr (q z) = localValue z := by
  obtain ⟨u,hu⟩ := character_lift (global.comp d) (localValue.comp d) h
  have kills (z : B) (hz : q z = 0) : (localValue - u.comp global) z = 0 := by
    obtain ⟨a,rfl⟩ := ex z hz
    exact sub_eq_zero.mpr (hu a).symm
  obtain ⟨tr,htr⟩ := additive_lift q hq _ kills
  refine ⟨tr,fun z hz => ?_⟩
  rw [htr,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,hz,map_zero,sub_zero]

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)
  (cε : Continuous ε) (j : ℕ)
local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
local notation "A" => ZMod (p^j)
local notation "U" => Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cε j)
local notation "cu" => Unified.primal_continuous (Unified.unitRep (p^j)) (ff_digits_lc cε j)
local notation "Z" => cycles loc hc U cu
local notation "δ" => delta loc hc U cu

theorem trace_descent
    (t : ∀ i, (L i → L i → A) →+ RationalCircle)
    (add : ∀ i z, IsLocallyConstant (Function.uncurry z) →
      Closed ((digits j ε).comp (loc i)) z →
      t i z = inv i (fun g h => embed (p^j) (z g h)))
    (kill : ∀ i z, IsLocallyConstant (Function.uncurry z) →
      Closed ((digits j ε).comp (loc i)) z →
      Coboundary ((digits j ε).comp (loc i)) z → t i z = 0)
    (recip : ∀ z : (U).Z2, ∑ i, inv i (fun g h => embed (p^j) (z.val (loc i g) (loc i h))) = 0) :
    ∃ tr : H3 loc hc U cu →+ RationalCircle,
      ∀ x : Z, x.val.1 = 0 →
        tr ((δ).range.mkQ x) = ∑ i, inv i (fun g h => embed (p^j) (x.val.2 i (g,h))) := by
  let gl : Z →+ C3 Q A := AddMonoidHom.mk' (fun x => x.val.1) (fun _ _ => rfl)
  let vl : Z →+ RationalCircle := AddMonoidHom.mk'
    (fun x => ∑ i, t i (fun g h => x.val.2 i (g,h))) (by
      intro x y
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => map_add (t i)
        (fun g h => x.val.2 i (g,h)) (fun g h => y.val.2 i (g,h))))
  have hz (z : Z) (h : gl z = 0) :
      vl z = ∑ i, inv i (fun g h => embed (p^j) (z.val.2 i (g,h))) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine add i _ ((IsLocallyConstant.iff_continuous _).mpr (z.val.2 i).continuous) ?_
    have e := ((cycles_iff loc hc U cu _).mp z.property).2 i
    change z.val.1 = 0 at h
    rw [h,map_zero,neg_zero] at e
    intro x y w
    exact DFunLike.congr_fun e (x,y,w)
  have hk (a : CompactTwo Q A V L) (h : gl (δ a) = 0) : vl (δ a) = 0 := by
    let u : Q → Q → A := fun g k => a.1 (g,k)
    have lc : IsLocallyConstant (Function.uncurry u) :=
      (IsLocallyConstant.iff_continuous _).mpr a.1.continuous
    have closed : Closed (digits j ε) u := by
      intro x y w
      exact DFunLike.congr_fun (show (δ a).val.1 = 0 from h) (x,y,w)
    let z : (U).Z2 := ⟨u,lc,assoc_of_closed closed⟩
    have eq (i : V) : t i (fun g k => (δ a).val.2 i (g,k)) =
        -inv i (fun g k => embed (p^j) (z.val (loc i g) (loc i k))) := by
      let v := fun g k => u (loc i g) (loc i k)
      let b : L i → A := fun g => a.2 i g
      let ω := (digits j ε).comp (loc i)
      let d := fun g k => (ω g).val * b k - b (g*k) + b g
      have hv : Closed ω v := by
        intro g k w
        unfold v
        rw [map_mul,map_mul]
        exact closed _ _ _
      have he := add i v (lc.comp_continuous ((hc i).prodMap (hc i))) hv
      have hb : IsLocallyConstant b := (IsLocallyConstant.iff_continuous _).mpr (a.2 i).continuous
      have lw := (ff_digits_lc cε j).comp_continuous (hc i)
      have lw' : IsLocallyConstant ω := lw
      have ht : t i d = 0 := kill i d (continuous_delta lw' b hb) (closed_delta b) ⟨b,hb,fun _ _ => rfl⟩
      have ha : (fun g k => (δ a).val.2 i (g,k)) = -v - d := by
        rw [delta_formula]
        rfl
      rw [ha,map_sub,map_neg,ht,sub_zero,he]
    change (∑ i, t i (fun g k => (δ a).val.2 i (g,k))) = 0
    rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_neg_distrib,recip,neg_zero]
  obtain ⟨tr,htr⟩ := corrected_character (δ).toAddMonoidHom (δ).range.mkQ.toAddMonoidHom
    (δ).range.mkQ_surjective (fun _ h => (Submodule.Quotient.mk_eq_zero _).mp h) gl vl hk
  exact ⟨tr,fun x h => (htr x h).trans (hz x h)⟩

#print axioms trace_descent
end GlobalProof.FF.Brauer
end
