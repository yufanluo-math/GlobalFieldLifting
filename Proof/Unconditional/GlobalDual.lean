module

public import Unconditional.GlobalChar
public import Unconditional.GlobalShift
public import GlobalProof.FFArUnramified

@[expose] public section


/-! The finite Cartier dual for arbitrary discrete, finite ℤ-modules. -/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} (A : Selmer.Action ℤ G)
  (kill : ∀ a : A.M, p^j • a = 0)

omit [IsTopologicalGroup G] in
theorem scalar_one {x : RationalCircle} (h : p^j • x = 0) :
    cycloRep j (1 : ℤ_[p]ˣ) • x = x := by
  obtain ⟨u,rfl⟩ := embed_range h
  change (PadicInt.toZModPow j (1 : ℤ_[p])).val • embed (p^j) u = _
  rw [← embed_mul,map_one,one_mul]

omit [IsTopologicalGroup G] in
theorem scalar_mul {x : RationalCircle} (h : p^j • x = 0) (a b : ℤ_[p]ˣ) :
    cycloRep j (a*b) • x = cycloRep j a • cycloRep j b • x := by
  obtain ⟨u,rfl⟩ := embed_range h
  unfold cycloRep
  rw [← embed_mul,← embed_mul,← embed_mul,Units.val_mul,map_mul (PadicInt.toZModPow j),mul_assoc]

def dualOp (ε : G →* ℤ_[p]ˣ) (j : ℕ) (g : G) : Char A.M →+ Char A.M :=
  AddMonoidHom.mk'
    (fun f : Char A.M => AddMonoidHom.mk'
      (fun x => cycloRep j (ε g) • f (A.act g⁻¹ x))
      (by intro x y; rw [map_add,map_add,smul_add]))
    (fun f k => AddMonoidHom.ext fun x => smul_add (cycloRep j (ε g)) (f (A.act g⁻¹ x)) (k (A.act g⁻¹ x)))

omit [IsTopologicalGroup G] in
theorem dualOp_apply (g : G) (f : Char A.M) (x : A.M) :
    dualOp A ε j g f x = cycloRep j (ε g) • f (A.act g⁻¹ x) := rfl

include kill
omit [Fact p.Prime] [IsTopologicalGroup G] in
theorem char_kill (f : Char A.M) (x : A.M) : p^j • f x = 0 := by
  rw [← map_nsmul,kill,map_zero]

omit [IsTopologicalGroup G] in
theorem dualOp_mul (g h : G) (f : Char A.M) :
    dualOp A ε j (g*h) f = dualOp A ε j g (dualOp A ε j h f) := by
  apply AddMonoidHom.ext
  intro x
  rw [dualOp_apply,dualOp_apply,dualOp_apply,map_mul,mul_inv_rev,map_mul,
    LinearEquiv.mul_apply,scalar_mul (char_kill A kill f _)]

omit [IsTopologicalGroup G] in
theorem dualOp_one (f : Char A.M) : dualOp A ε j 1 f = f := by
  apply AddMonoidHom.ext
  intro x
  rw [dualOp_apply,map_one,inv_one,map_one]
  exact scalar_one (char_kill A kill f x)

def dualAct (ε : G →* ℤ_[p]ˣ) (g : G) : Char A.M ≃ₗ[ℤ] Char A.M :=
  {
    __ := (dualOp A ε j g).toIntLinearMap
    invFun := dualOp A ε j g⁻¹
    left_inv f := by
      change dualOp A ε j g⁻¹ (dualOp A ε j g f) = f
      rw [← dualOp_mul A kill,inv_mul_cancel,dualOp_one A kill]
    right_inv f := by
      change dualOp A ε j g (dualOp A ε j g⁻¹ f) = f
      rw [← dualOp_mul A kill,mul_inv_cancel,dualOp_one A kill] }

def dual (fin : Finite A.M) (hc : Continuous ε) : Selmer.Action ℤ G where
  M := ModuleCat.of ℤ (Char A.M)
  act := {
    toFun := dualAct A kill ε
    map_one' := LinearEquiv.ext (dualOp_one A kill)
    map_mul' g h := LinearEquiv.ext (dualOp_mul A kill g h) }
  lc f := by
    have lc : IsLocallyConstant (fun g x => dualOp A ε j g f x) := by
      refine finite_pi (fun x => ?_)
      exact ((ff_digits_lc hc j).prodMk ((A.lc x).comp_continuous continuous_inv)).comp
        (fun t => t.1.val.val • f t.2)
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [lc.eventually_eq g] with h he
    exact AddMonoidHom.ext fun x => congrFun he x

def dualPair (fin : Finite A.M) (hc : Continuous ε) : FiniteDual A (dual A kill fin hc) ε j where
  finiteT := fin
  finiteD := char_finite A.M
  torsionT := kill
  torsionD f := by
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.smul_apply]
    exact char_kill A kill f x
  e := {
    pair := AddMonoidHom.eval
    balanced := by
      intro s x y
      have hs : (Int.cast s : ℤ) = s := Int.cast_id
      rw [← hs,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul,
        map_zsmul,AddMonoidHom.smul_apply] }
  perfect := Function.bijective_id
  twist g x y := by
    change Char A.M at y
    change cycloRep j (ε g) • y (A.act g⁻¹ (A.act g x)) = cycloRep j (ε g) • y x
    rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl

#print axioms dualPair
end GlobalProof.FF.GlobalLong
end
