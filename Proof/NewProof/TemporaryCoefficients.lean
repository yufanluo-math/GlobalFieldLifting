module

public import NewProof.TemporaryFiber
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Prime-field coefficients and the literal trace-zero kernel

The scalar structure is supplied by the elementary exponent argument.
The action is trace-zero conjugation, with no division by the rank.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Moving
variable {R ι Γ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group Γ]
    {π : R} {I : Ideal R} {p a m w : ℕ}

abbrev T (ι : Type) [Fintype ι] (I : Ideal R) (w : ℕ) :=
  principalTraceZero ι (trunc I w)

omit [DecidableEq ι] in
abbrev scalar (ι : Type) [Fintype ι] (hp : (p : R) ∈ I^w) : Module (ZMod p) (T ι I w) :=
  AddCommGroup.zmodModule fun x => by
    have e : (p : trunc I w) = 0 := by
      rw [← map_natCast (proj I w)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [← Nat.cast_smul_eq_nsmul (trunc I w),e,zero_smul]

section Action
variable (p) [Module (ZMod p) (T ι I w)]

def action (Q : Γ →* GL ι (trunc I w)) : Γ →* (T ι I w ≃ₗ[ZMod p] T ι I w) where
  toFun g :=
    { (traceZeroConjugation (Q g)) with
      map_smul' := fun c x => map_smul ((traceZeroConjugation (Q g)).toAddMonoidHom.toZModLinearMap p) c x }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact DFunLike.congr_fun (map_one (Window.adjoint Q)) x
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    exact DFunLike.congr_fun (map_mul (Window.adjoint Q) g h) x

theorem act_scalar (Q : Γ →* GL ι (trunc I w)) (g : Γ) (u : trunc I w) (v : T ι I w) :
    action p Q g (u • v) = u • action p Q g v := map_smul (Window.adjoint Q g) u v

end Action

variable [IsDomain R]

def matrixKernel (ι : Type) [Fintype ι] [DecidableEq ι] (hI : I = principalAdicIdeal π)
    (hπ : π ≠ 0) (hw : w ≤ a) :
    Kernel (T ι I w) (gamma (ι:=ι) (layerIdeal I (a+w)) a) := by
  subst I
  let E := principalTraceZeroExp (ι:=ι) π a w hw
  refine ⟨insertSectionCoefficient E,fun x y => map_mul E _ _,?_,?_,?_⟩
  · intro x
    obtain ⟨hp,hd⟩ := principalTraceZeroExp_one π hπ a w hw x
    refine ⟨?_,hd⟩
    change _ ∈ principal _ _
    rw [Mixed.layer_principal _ (Nat.le_add_right a w)]
    exact hp
  · intro U hU
    have hp := gamma_principal hU
    rw [Mixed.layer_principal _ (Nat.le_add_right a w)] at hp
    exact principalTraceZeroExp_exists π hπ a w hw U hp hU.2
  · intro x y he
    exact principalTraceZeroExp_injective (ι:=ι) π hπ a w hw he

variable {hI : I = principalAdicIdeal π} {hπ : π ≠ 0} {hw : w ≤ a}

theorem matrixKernel_shorten (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)
    (ha : a ≤ m) (x : T ι I w) :
    GeneralLinearGroup.map (red I (Nat.add_le_add_right ha w))
        ((matrixKernel ι hI hπ (hw.trans ha)).inc x) =
      (matrixKernel ι hI hπ hw).inc (proj I w (π^(m-a)) • x) := by
  subst I
  exact Window.kernel_shorten π ha hw x

theorem matrixKernel_action (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)
    (U : GL ι (trunc I (a+w))) (v : T ι I w) :
    U * (matrixKernel ι hI hπ hw).inc v * U⁻¹ =
      (matrixKernel ι hI hπ hw).inc
        (traceZeroConjugation (GeneralLinearGroup.map (red I (Nat.le_add_left w a)) U) v) := by
  subst I
  apply mul_inv_eq_of_eq_mul
  exact principalSectionAction_conj π a w hw (fun _ : Unit => U) () v

#print axioms matrixKernel
#print axioms matrixKernel_action
end NewProof.Temporary
end
