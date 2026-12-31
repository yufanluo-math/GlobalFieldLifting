module

public import Unconditional.BrauerHasse
public import Unconditional.BrauerLocalChange

@[expose] public section


/-! A single global change of representative gives the same local
invariant at every chosen prolongation. For a conjugated local
homomorphism the embedding on coefficients uses the inverse. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number NewProof.Selmer
set_option Elab.async false
set_option maxRecDepth 11500
set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 115000
variable {K : Type} [Field K] (k₀ : Type) [Field k₀] [Finite k₀]
    [Algebra (RatFunc k₀) K] [FunctionField k₀ K] (a : Point K)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "A" => actualModel k₀ a

def branchMap (σ : Γ) : Gal((A).E/(A).F) →* Γ :=
  (MulAut.conj σ).toMonoidHom.comp ((D a).subtype.comp (A).comparison.e.toMonoidHom)

theorem branchMap_continuous (σ : Γ) : Continuous (branchMap k₀ a σ) :=
  (continuous_const.mul (continuous_subtype_val.comp (A).comparison.he)).mul continuous_const

def localize (σ : Γ) (x : Ωˣ) : (A).Eˣ :=
  Function.invFun (fun y : (A).Eˣ => (A).comparison.j y.val) ((A).comparison.B (σ⁻¹ x.val))

theorem localize_value (σ : Γ) (x : Ωˣ) (hs : IsSeparable K x.val) :
    (A).comparison.j (localize k₀ a σ x).val = (A).comparison.B (σ⁻¹ x.val) := by
  obtain ⟨y,hy⟩ := actualModel_separable k₀ a (σ⁻¹ x.val)
    (IsSeparable.map (σ⁻¹).toAlgHom (σ⁻¹).injective hs)
  have hn : y ≠ 0 := by
    intro h
    rw [h,map_zero] at hy
    exact x.ne_zero ((map_eq_zero_iff _ (σ⁻¹).injective).mp
      ((map_eq_zero_iff _ (A).comparison.B.injective).mp hy))
  exact Function.invFun_eq (f:=fun y : (A).Eˣ => (A).comparison.j y.val)
    (show (A).comparison.B (σ⁻¹ x.val) ∈ Set.range _ from ⟨Units.mk0 y hn,hy.symm⟩)

theorem localize_action (σ : Γ) (g : Gal((A).E/(A).F)) (x : Ωˣ) (hs : IsSeparable K x.val) :
    (A).comparison.j (action (A).F (A).E g (localize k₀ a σ x)).val =
      (A).comparison.B (σ⁻¹ (action K Ω (branchMap k₀ a σ g) x).val) := by
  have eq : σ⁻¹ * branchMap k₀ a σ g = ((A).comparison.e g).val * σ⁻¹ := by
    change σ⁻¹ * (σ * ((A).comparison.e g).val * σ⁻¹) = _
    rw [mul_assoc σ,inv_mul_cancel_left]
  change (A).comparison.j (g (localize k₀ a σ x).val) =
    (A).comparison.B ((σ⁻¹ * branchMap k₀ a σ g) x.val)
  rw [eq]
  exact ((A).comparison.comm g _ _ (localize_value k₀ a σ x hs).symm).symm

variable {p : ℕ} [Fact p.Prime]
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (k : Type) [Field k] [Finite k] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K] (m : ℕ) [NeZero m]

theorem root_trace (x : Kˣ) (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (b : Γ → Ωˣ) (lb : IsLocallyConstant b) (bs : ∀ g, IsSeparable K (b g).val)
    (he : ∀ g h, rootFactor r j w g h = cyclicFactor k m x g h *
      (action K Ω g (b h) / b (g*h) * b g)) (σ : Γ) :
    Normalize.trace (actualModel k₀) r (invariants (actualModel k₀)) a σ
      (fun g h => embed (p^j) (w (σ*g.val*σ⁻¹) (σ*h.val*σ⁻¹))) = symbol k m k₀ x a σ := by
  let q := branchMap k₀ a σ
  let f (g : Gal((A).E/(A).F)) := localize k₀ a σ (b (q g))
  have lf : IsLocallyConstant f :=
    (lb.comp_continuous (branchMap_continuous k₀ a σ)).comp (localize k₀ a σ)
  let u : TwoUnits (A).F (A).E := fun g h =>
    read (A).comparison r σ (embed (p^j) (w (q g) (q h)))
  have eq (g h : Gal((A).E/(A).F)) : u g h = localFactor k m k₀ a x σ g h *
      (action (A).F (A).E g (f h) / f (g*h) * f g) := by
    apply read_eq
    have t := he (q g) (q h)
    change (roots (r.primitive j) (w (q g) (q h))).toMul = _ at t
    rw [← root_eq, t,← map_mul q]
    unfold f
    simp only [Units.val_mul,Units.val_div_eq_div_val,map_mul,map_div₀,localize_action k₀ a σ g _ (bs _),
      localize_value k₀ a σ _ (bs _),localFactor_value]
    rfl
  exact congrArg (inv (A).F (A).E)
    (change_read _ u (localFactor_closed k m k₀ a x σ) f lf eq)

#print axioms root_trace
end GlobalProof.FF.Brauer
end
