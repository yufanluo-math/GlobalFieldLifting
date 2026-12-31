module

public import Unconditional.ShapiroOrder
public import Unconditional.BrauerProduct

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
open GlobalProof.FF.Shapiro LiftingAudit.FiniteSelmerExactCount
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

variable {Q G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p j : ℕ} [Fact p.Prime]
    {χ : Q →* ℤ_[p]ˣ} {T B : Selmer.Action ℤ Q} (e : FiniteDual T B χ j)
    (W : Cosets Q G)

abbrev indRes (W : Cosets Q G) (T : Selmer.Action ℤ Q) :=
  W.ind (T.restrict W.i W.ci)

omit [IsTopologicalGroup G] in
theorem over_fin (T : Selmer.Action ℤ Q) (fin : Finite T.M) : Finite (indRes W T).M :=
  by
    haveI : Finite (T.restrict W.i W.ci).M := fin
    exact W.ind_fin (T.restrict W.i W.ci)

omit [IsTopologicalGroup G] in
theorem over_kill (T : Selmer.Action ℤ Q) (n : ℕ) (kill : ∀ x : T.M, n • x = 0) :
    ∀ x : (indRes W T).M, n • x = 0 := W.ind_kill (T.restrict W.i W.ci) n kill

omit [IsTopologicalGroup G] in
theorem over_card (triv : ∀ h y, B.act (W.i h) y = y) :
    Nat.card (indRes W B).H0 = Nat.card B.M := by
  rw [Nat.card_congr (Equiv.ofBijective _ (W.iso0 (B.restrict W.i W.ci)))]
  exact card_invariants (B.restrict W.i W.ci) triv

def moved (g : Q) : T.M →+ B.M →+ RationalCircle :=
  AddMonoidHom.mk' (fun x => (e.e.pair (T.act g x)).comp (B.act g).toAddEquiv.toAddMonoidHom)
    (fun _ _ => by rw [map_add,map_add]; rfl)

omit [IsTopologicalGroup Q] in
theorem moved_perfect (g : Q) : Function.Bijective (moved e g).flip := by
  constructor
  · intro x x' h
    apply (B.act g).injective
    apply e.perfect.1
    apply AddMonoidHom.ext
    intro a
    obtain ⟨t,rfl⟩ := (T.act g).surjective a
    exact DFunLike.congr_fun h t
  · intro f
    obtain ⟨y,hy⟩ := e.perfect.2 (f.comp (T.act g).symm.toAddEquiv.toAddMonoidHom)
    obtain ⟨z,rfl⟩ := (B.act g).surjective y
    refine ⟨z,AddMonoidHom.ext fun x => ?_⟩
    change (e.e.pair.flip (B.act g z)) (T.act g x) = _
    rw [hy]
    exact congrArg f ((T.act g).symm_apply_apply x)

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem moved_act (T : Selmer.Action ℤ Q) (w : W.X) (g : Q) (t : T.M) :
    T.act (W.r w)⁻¹ (T.act (W.i (W.u w g)) t) =
      T.act g (T.act (W.r (W.shift g w))⁻¹ t) := by
  have he : (W.r w)⁻¹ * W.i (W.u w g) = g * (W.r (W.shift g w))⁻¹ := by
    apply mul_right_cancel (b:=W.r (W.shift g w))
    rw [mul_assoc,W.rule,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
  rw [← LinearEquiv.mul_apply,← map_mul,he,map_mul,LinearEquiv.mul_apply]

variable [Fintype W.X]

def overDual : FiniteDual (indRes W T) (indRes W B) χ j where
  finiteT := over_fin W _ e.finiteT
  finiteD := over_fin W _ e.finiteD
  torsionT := over_kill W _ _ e.torsionT
  torsionD := over_kill W _ _ e.torsionD
  e := {
    pair := Brauer.productPair (X:=fun _ : W.X => T.M) (Y:=fun _ => B.M)
      (fun w => moved e (W.r w)⁻¹)
    balanced := by
      intro a x y
      have hs : (Int.cast a : ℤ) = a := Int.cast_id
      rw [← hs,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul,
        map_zsmul,AddMonoidHom.smul_apply] }
  perfect := (Brauer.product_perfect (X:=fun _ : W.X => T.M) (Y:=fun _ => B.M)
    (fun w => moved e (W.r w)⁻¹)
    (fun _ => moved_perfect (swapDual e) _) (fun _ => moved_perfect e _)).2
  twist := by
    intro g x y
    change (∑ w, moved e (W.r w)⁻¹ (T.act (W.i (W.u w g)) (x (W.shift g w)))
      (B.act (W.i (W.u w g)) (y (W.shift g w)))) =
      cycloRep j (χ g) • (∑ w, moved e (W.r w)⁻¹ (x w) (y w))
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (W.shEquiv g) _ _ (fun w => ?_)
    change e.e.pair (T.act (W.r w)⁻¹ (T.act (W.i (W.u w g)) _))
      (B.act (W.r w)⁻¹ (B.act (W.i (W.u w g)) _)) = _
    rw [moved_act W,moved_act W,e.twist]
    rfl

omit [IsTopologicalGroup G] in
theorem sum_surj (T : Selmer.Action ℤ Q) : Function.Surjective (W.sumMap T).map := by
  classical
  intro t
  refine ⟨Pi.single W.o t,?_⟩
  change (∑ w, T.act (W.r w)⁻¹ ((Pi.single W.o t : W.X → T.M) w)) = _
  rw [Finset.sum_eq_single W.o]
  · rw [Pi.single_eq_same,W.ro,inv_one,map_one]
    rfl
  · intro w _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

#print axioms overDual
#print axioms sum_surj
end GlobalProof.FF.Descent
end
