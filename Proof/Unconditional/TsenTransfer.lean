module

public import Unconditional.TsenPGroup

@[expose] public section


/-! Explicit multiplicative restriction and transfer. We use the
transition coefficients along the permutation of the left cosets. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open NewProof.Temporary.PT GlobalProof.FF.Brauer
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1350000

variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]
  {z : G → G → A}

theorem transition (hz : Cocycle z) (b : G → A)
    (g h r s t u v : G) (hu : t*u = g*s) (hv : s*v = h*r)
    (hb : z u v = factor b u v) :
    z g h * (z (g*h) r * (t • b (u*v)) / z t (u*v)) =
      (z g s * (t • b u) / z t u) * (g • (z h r * (s • b v) / z s v)) := by
  have a₁ := hz g h r
  have a₂ := hz g s v
  have a₃ := hz t u v
  rw [hv] at a₂
  rw [hu,hb,factor,smul_div',smul_mul',← mul_smul,hu] at a₃
  rw [smul_div',smul_mul',← mul_smul g s]
  apply Additive.ofMul.injective
  have e₁ := congrArg Additive.ofMul a₁
  have e₂ := congrArg Additive.ofMul a₂
  have e₃ := congrArg Additive.ofMul a₃
  simp only [ofMul_mul,ofMul_div] at e₁ e₂ e₃ ⊢
  rw [show Additive.ofMul (z (g*h) r) = _ from eq_sub_of_add_eq' e₁,
      show Additive.ofMul (z g (h*r)) = _ from eq_sub_of_add_eq' e₂.symm,
      show Additive.ofMul (z (g*s) v) = _ from eq_sub_of_add_eq' e₃]
  abel

theorem transfer [Finite G] (H : Subgroup G) (hz : Cocycle z) (b : G → A)
    (hb : ∀ g h, g ∈ H → h ∈ H → z g h = factor b g h) :
    ∃ d : G → A, ∀ g h, z g h ^ H.index = factor d g h := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  let r (q : G ⧸ H) := q.out
  let u (g : G) (q : G ⧸ H) := (r (g • q))⁻¹ * (g * r q)
  have mem (g : G) (q : G ⧸ H) : u g q ∈ H := by
    apply QuotientGroup.eq.mp
    exact (QuotientGroup.out_eq' (g • q)).trans (MulAction.Quotient.coe_smul_out H g q).symm
  have r_mul (g : G) (q : G ⧸ H) : r (g • q) * u g q = g * r q := mul_inv_cancel_left _ _
  have u_mul (g h : G) (q : G ⧸ H) : u (g*h) q = u g (h • q) * u h q := by
    apply mul_left_cancel (a:=r ((g*h) • q))
    rw [r_mul,mul_smul,← mul_assoc,r_mul,mul_assoc,mul_assoc,r_mul]
  let c (g : G) (q : G ⧸ H) := z g (r q) * (r (g • q) • b (u g q)) / z (r (g • q)) (u g q)
  have tr (g h : G) (q : G ⧸ H) : z g h * c (g*h) q = c g (h • q) * (g • c h q) := by
    unfold c
    rw [u_mul,mul_smul]
    exact transition hz b g h _ _ _ _ _ (r_mul g _) (r_mul h _) (hb _ _ (mem _ _) (mem _ _))
  let d (g : G) := ∏ q, c g q
  refine ⟨d,fun g h => ?_⟩
  have t := Finset.prod_congr (s₁:=Finset.univ) rfl (fun q _ => tr g h q)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Finset.prod_mul_distrib,← Finset.smul_prod'] at t
  have cc : (∏ q, c g (h • q)) = d g := Equiv.prod_comp (MulAction.toPerm h) (c g)
  rw [cc,← Nat.card_eq_fintype_card,← H.index_eq_card] at t
  rw [factor,← t,mul_div_cancel_right]

#print axioms transfer
end GlobalProof.FF.Tsen
end
