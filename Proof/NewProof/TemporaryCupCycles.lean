module

public import NewProof.TemporaryCompactH2
public import NewProof.TemporaryCompactH3
public import NewProof.TemporaryDualH1

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact cup product of a degree-two cycle and a dual one-cocycle

The two resulting cochains are the usual inhomogeneous cups. All
translations, including the cyclotomic action, are kept in the formulas.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  {S : Finset P} [Fintype L] [DecidableEq P] {t : L → B}
local notation "A" => ZMod m
local notation "Vd" => (M →ₗ[A] A)
local notation "Y" => tests X σ ρ χ (places X t)
local notation "Z" => cycles₂ X σ ρ t

omit [Fintype L] [DecidableEq P] in
theorem ev_product (η : tests X σ ρ χ S) (x y z : G) (v : M) :
    ev σ ρ χ x (η.val (y*z)) v =
    ev σ ρ χ x (η.val y) v + ev σ ρ χ (x*y) (η.val z) v := by
  simp only [ev,η.property.2.1,map_mul,Units.val_mul,mul_inv_rev,
    LinearEquiv.mul_apply,mul_add,mul_assoc]

def firstCup (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (c : G → G → M) (η : G → Vd) : Scalar₃ G m :=
  fun g h k => ev σ ρ χ (g*h) (η k) (c g h)

def secondCup (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (t : L → B) (b : Locals X t M) (η : G → Vd) : Local₂ X t m :=
  fun i => cup X σ ρ χ (t i) (b i) η

variable {c : G → G → M} {b : Locals X t M}

theorem first_closed (u : Cone X σ ρ t c b) (η : Y) :
    Closed₃ (χ.comp σ) (firstCup σ ρ χ c η.val) := by
  intro w x y z
  simp only [firstCup,MonoidHom.comp_apply]
  rw [← eval_translate w (x*y),ev_product η (w*x) y z,← mul_assoc]
  rw [← sub_eq_zero.mp (u.dc w x y)]
  simp only [ev,map_add,map_sub,mul_add,mul_sub]
  abel

theorem second_closed (u : Cone X σ ρ t c b) (η : Y)
    (i : L) (x y z : X.decomp (t i)) :
    let w := secondCup X σ ρ χ t b η.val i
    (χ (σ x)).val * w y z - w (x*y) z + w x (y*z) - w x y =
      -firstCup σ ρ χ c η.val x y z := by
  simp only [secondCup,cup,firstCup,Subgroup.coe_mul]
  rw [← eval_translate (x:G) y,ev_product η x y z]
  have he := neg_eq_iff_eq_neg.mpr (u.db i x y)
  rw [← he]
  simp only [ev,map_neg,map_add,map_sub,mul_neg,mul_add,mul_sub]
  abel

theorem cup_cycle [IsTopologicalGroup G] (lc : IsLocallyConstant σ)
    (hs : X.Supported (places X t) σ) (u : Cone X σ ρ t c b) (η : Y) :
    Cone₃ X (χ.comp σ) t (firstCup σ ρ χ c η.val) (secondCup X σ ρ χ t b η.val) where
  lc := by
    have ca : Continuous (fun s : G × G × G => (s.1,s.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have cb : Continuous (fun s : G × G × G => s.2.2) := continuous_snd.comp continuous_snd
    exact lc_pair ((lc.comp_continuous (continuous_mul.comp ca)).prodMk
      (η.property.1.comp_continuous cb)) (u.lc.comp_continuous ca)
      (fun a v => (χ a.1).val * a.2 (ρ a.1⁻¹ v))
  support := by
    intro r hr g hg x y z
    have h : η.val (z*g) = η.val z := by
      apply LinearMap.ext
      intro v
      rw [η.property.2.1,η.property.2.2 r hr g hg,LinearMap.zero_apply,mul_zero,add_zero]
    obtain ⟨h₁,h₂⟩ := u.support r hr g hg x y
    simp only [firstCup,ev,map_mul,hs r hr g hg,mul_one,h,h₁,h₂,and_self]
  dc := first_closed u η
  local_lc := by
    intro i
    have cf : Continuous (fun s : X.decomp (t i) × X.decomp (t i) => (s.1:G)) :=
      continuous_subtype_val.comp continuous_fst
    have cs : Continuous (fun s : X.decomp (t i) × X.decomp (t i) => (s.2:G)) :=
      continuous_subtype_val.comp continuous_snd
    exact lc_pair ((lc.comp_continuous cf).prodMk (η.property.1.comp_continuous cs))
      ((u.local_lc i).comp_continuous continuous_fst) (fun a v => (χ a.1).val * a.2 (ρ a.1⁻¹ v))
  db := second_closed u η

def cupCycle [IsTopologicalGroup G] (lc : IsLocallyConstant σ)
    (hs : X.Supported (places X t) σ) (z : Z) (η : Y) : cycles₃ X (χ.comp σ) t :=
  ⟨(firstCup σ ρ χ z.val.1 η.val,secondCup X σ ρ χ t z.val.2 η.val),cup_cycle lc hs z.property η⟩

#print axioms cup_cycle
end NewProof.Temporary.PT
end
