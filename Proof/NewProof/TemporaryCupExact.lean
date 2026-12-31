module

public import NewProof.TemporaryCupCycles

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact cups with boundaries

If the degree-two pair is a boundary of (f,a), the primitive of the
degree-three pair is the cup of (f,a) with the test. For a dual
coboundary, use the same primitive as in the scaled vanishing proof.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  [Fintype L] [DecidableEq P] {t : L → B}
local notation "A" => ZMod m
local notation "Vd" => (M →ₗ[A] A)
local notation "Y" => tests X σ ρ χ (places X t)
local notation "Z" => cycles₂ X σ ρ t

omit [Fintype L] [DecidableEq P] [TopologicalSpace G] in
theorem self_translate (x : G) (e : Vd) (v : M) :
    ev σ ρ χ x e (ρ (σ x) v) = (χ (σ x)).val * e v := by
  rw [ev,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

variable (lc : IsLocallyConstant σ) (hs : X.Supported (places X t) σ)
    {z : cycles₂ X σ ρ t} {η : tests X σ ρ χ (places X t)}

include lc hs in
theorem first_boundary (hz : z ∈ boundaries₂ X σ ρ t) (η : Y) :
    Exact₃ X (χ.comp σ) t (firstCup σ ρ χ z.val.1 η.val)
      (secondCup X σ ρ χ t z.val.2 η.val) := by
  obtain ⟨f,a,hf,sf,df,ef⟩ := hz
  let α := fun x y => ev σ ρ χ x (η.val y) (f x)
  let u := fun i (g : X.decomp (t i)) => η.val g (a i)
  refine ⟨α,u,⟨?_,?_,?_⟩,?_,?_⟩
  · exact lc_pair ((lc.prodMk hf).comp_continuous continuous_fst)
      (η.property.1.comp_continuous continuous_snd) (fun y e => (χ y.1).val * e (ρ y.1⁻¹ y.2))
  · intro r hr g hg x y
    have h : η.val (y*g) = η.val y := by
      apply LinearMap.ext
      intro v
      rw [η.property.2.1,η.property.2.2 r hr g hg,LinearMap.zero_apply,mul_zero,add_zero]
    simp only [α,ev,map_mul,hs r hr g hg,mul_one,h,sf r hr g hg,and_self]
  · intro x y w
    simp only [α,firstCup,MonoidHom.comp_apply,df]
    rw [← eval_translate x y,ev_product η x y w]
    simp only [ev,map_add,map_sub,mul_add,mul_sub]
    abel
  · exact fun i => (η.property.1.comp_continuous continuous_subtype_val).comp (fun e => e (a i))
  · intro i x y
    simp only [secondCup,cup,u,ef,α,Subgroup.coe_mul,MonoidHom.comp_apply,η.property.2.1]
    rw [← self_translate (ρ:=ρ) (x:G) (η.val y)]
    simp only [ev,map_neg,map_sub,mul_neg,mul_sub]
    abel

variable [IsTopologicalGroup G]

include lc hs in
theorem second_boundary (z : Z) (hη : η ∈ dualBoundaries X σ ρ χ (places X t)) :
    Exact₃ X (χ.comp σ) t (firstCup σ ρ χ z.val.1 η.val)
      (secondCup X σ ρ χ t z.val.2 η.val) := by
  obtain ⟨e,he⟩ := hη
  have h : Cone X σ ρ t z.val.1 z.val.2 := z.property
  have pr := primitive_scaled (f := id) (η := η.val) (e := e) (c' := z.val.1)
    lc hs h (fun _ _ => rfl) (fun _ _ => rfl) he
  refine ⟨_,fun i x => ev σ ρ χ x e (z.val.2 i x),⟨pr.lc,pr.support,pr.eq⟩,?_,?_⟩
  · intro i
    exact lc_pair (lc.comp_continuous continuous_subtype_val) (h.local_lc i)
      (fun γ v => (χ γ).val * e (ρ γ⁻¹ v))
  · intro i x y
    have H := local_scaled (f := id) (η := η.val) (e := e) (b' := z.val.2) h
      (fun _ _ => rfl) (fun _ _ => rfl) he i
    have eq := congrFun (congrFun H x) y
    simp only [Pi.add_apply,restrict₂,mul_neg] at eq
    simp only [secondCup,MonoidHom.comp_apply,Subgroup.coe_mul]
    rw [add_comm] at eq
    rw [eq_sub_iff_add_eq.mpr eq]
    abel

#print axioms first_boundary
#print axioms second_boundary
end NewProof.Temporary.PT
end
