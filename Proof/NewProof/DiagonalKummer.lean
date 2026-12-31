module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar fixed-Frobenius pairing

K is the local Galois group, E the multiplicative group of the separable
closure, m a positive integer prime to the residue characteristic. The
unramified additive character u takes value one on arithmetic Frobenius.
The external results are Hilbert 90, unramifiedness of roots of units,
and the local invariant of a cyclic algebra. These are separate fields,
with a cochain-level description of the last normalization. In particular
no cup-product evaluation on inertia is taken as an input.
-/
noncomputable section
namespace NewProof.Diagonal

variable {K E : Type*} [Group K] [TopologicalSpace K] [CommGroup E]
    {m : ℕ} [NeZero m] {τ : K} {χ : K →* (ZMod m)ˣ} {u : K → ZMod m}
    {inv : (K → K → ZMod m) → ZMod m}

def liftInt (u : K → ZMod m) (x : K) : ℤ := (u x).val

/-- Normalized data for a local field of residue characteristic prime to m.
The valuation is only used on fixed elements. In the cyclic-algebra clause
the representative multiplied by the coboundary of f is the standard
factor set a^d. -/
structure Kummer (E : Type*) [CommGroup E] (τ : K) (χ : K →* (ZMod m)ˣ)
    (u : K → ZMod m) (inv : (K → K → ZMod m) → ZMod m) where
  act : K →* MulAut E
  orbit : ∀ b : E, IsLocallyConstant fun x => act x b
  μ : ZMod m →+ Additive E
  inj : Function.Injective μ
  cyclo : ∀ x y, act x (μ y).toMul = (μ ((χ x).val*y)).toMul
  χlc : IsLocallyConstant (fun x => (χ x).val)
  unram : ∀ x y, u (x*y) = u x + u y
  ulc : IsLocallyConstant u
  hilbert90 : ∀ c : K → E, IsLocallyConstant c →
    (∀ x y, c (x*y) = c x * act x (c y)) → ∃ b : E, ∀ x, c x = act x b / b
  v : E → ℤ
  vdiv : ∀ a b : E, (∀ x, act x a = a) → (∀ x, act x b = b) →
    ∀ i : ℤ, v (a / b^i) = v a - i * v b
  root : E
  root_fixed : ∀ x, act x (root^m) = root^m
  uniformizer : v (root^m) = 1
  tame : act τ root / root = (μ 1).toMul
  units : ∀ b : E, (∀ x, act x (b^m) = b^m) → v (b^m) = 0 → act τ b = b
  cyclic : ∀ (a : E), (∀ x, act x a = a) →
    ∀ d : K → K → ℤ, (∀ x y, liftInt u x + liftInt u y - liftInt u (x*y) = (m:ℤ)*d x y) →
    ∀ f : K → E, IsLocallyConstant f →
    ∀ c : K → K → ZMod m, IsLocallyConstant (fun s : K × K => c s.1 s.2) →
    (∀ x y, (μ (c x y)).toMul * (f x * act x (f y) / f (x*y)) = a ^ d x y) →
    inv c = (v a : ZMod m)

namespace Kummer

variable (h : Kummer E τ χ u inv)

omit [NeZero m] in
theorem pow_mu (x : ZMod m) (j : ℤ) :
    (h.μ x).toMul ^ j = (h.μ ((j : ZMod m)*x)).toMul := by
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

omit [NeZero m] in
theorem pow_m (x : ZMod m) : (h.μ x).toMul ^ m = 1 := by
  rw [← zpow_natCast, h.pow_mu, Int.cast_natCast, ZMod.natCast_self, zero_mul, map_zero]
  rfl

omit [NeZero m] in
theorem inertia {b : E} (hb : ∀ x, h.act x (b^m) = b^m) (y : ZMod m)
    (hy : (h.μ y).toMul = h.act τ b / b) : y = (h.v (b^m) : ZMod m) := by
  let j := h.v (b^m)
  have he : (b / h.root^j)^m = b^m / (h.root^m)^j := by
    rw [div_pow, ← zpow_natCast (h.root^j), ← zpow_mul, mul_comm j,
      zpow_mul, zpow_natCast]
  have hu := h.units (b / h.root^j)
    (fun x => by rw [he,map_div,map_zpow,hb,h.root_fixed])
    (by rw [he,h.vdiv _ _ hb h.root_fixed,h.uniformizer,mul_one,show h.v (b^m) = j from rfl,sub_self])
  apply h.inj
  apply Additive.toMul.injective
  rw [hy, show (h.v (b^m) : ZMod m) = (j : ZMod m)*1 by rw [mul_one],
    ← h.pow_mu, ← h.tame, div_zpow]
  rw [map_div,map_zpow] at hu
  have hh := congrArg (fun x : E => x * (h.act τ h.root ^ j) * b⁻¹) hu
  simp only [div_mul_cancel] at hh
  rw [div_eq_mul_inv,hh,div_eq_mul_inv,div_eq_mul_inv]
  rw [mul_comm _ b⁻¹,mul_assoc b,inv_mul_cancel_left,mul_comm]

include h in
theorem fixed {κ : K → ZMod m} (hc : IsLocallyConstant κ)
    (hκ : ∀ x y, κ (x*y) = κ x + (χ x).val * κ y) :
    inv (fun x y => u x * ((χ x).val * κ y)) = κ τ := by
  have hm (x y : K) : (h.μ (κ (x*y))).toMul =
      (h.μ (κ x)).toMul * h.act x (h.μ (κ y)).toMul := by
    rw [hκ,h.cyclo,map_add]
    rfl
  obtain ⟨b,hb⟩ := h.hilbert90 (fun x => (h.μ (κ x)).toMul)
    (hc.comp (fun t => (h.μ t).toMul)) hm
  have ha (x : K) : h.act x (b^m) = b^m := by
    have hz := h.pow_m (κ x)
    rwa [hb,div_pow,div_eq_one,← map_pow] at hz
  have hd (x y : K) : (m:ℤ) ∣ liftInt u x + liftInt u y - liftInt u (x*y) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [liftInt,Int.cast_sub,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,
      h.unram,sub_self]
  choose d hd using hd
  let f := fun x => (h.act x b)^(liftInt u x)
  have hf : IsLocallyConstant f :=
    ((h.orbit b).prodMk h.ulc).comp (fun a => a.1 ^ (a.2.val : ℤ))
  have hl : IsLocallyConstant (fun s : K × K => u s.1 * ((χ s.1).val * κ s.2)) :=
    (((h.ulc.prodMk h.χlc).comp_continuous continuous_fst).prodMk
      (hc.comp_continuous continuous_snd)).comp (fun a => a.1.1 * (a.1.2 * a.2))
  rw [h.inertia ha _ (hb τ)]
  apply h.cyclic _ ha d hd f hf _ hl
  intro x y
  have hk : (h.μ ((χ x).val * κ y)).toMul = h.act (x*y) b / h.act x b := by
    rw [← h.cyclo,hb,map_div,map_mul]; rfl
  have hu : u x = (liftInt u x : ZMod m) := by simp [liftInt]
  have hg : h.act x (h.act y b) = h.act (x*y) b := by rw [map_mul]; rfl
  change (h.μ (u x * ((χ x).val * κ y))).toMul * (f x * h.act x (f y) / f (x*y)) = _
  rw [hu, ← h.pow_mu, hk, div_zpow]
  unfold f
  rw [map_zpow,hg, ← zpow_natCast b m, ← zpow_mul, ← hd]
  have hh : h.act (x*y) b ^ (liftInt u x + liftInt u y - liftInt u (x*y)) =
      b ^ (liftInt u x + liftInt u y - liftInt u (x*y)) := by
    rw [hd,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← map_pow,ha]
  rw [← hh,zpow_sub,zpow_add]
  simp only [div_eq_mul_inv,mul_assoc,inv_mul_cancel_left]

#print axioms fixed
end Kummer
end NewProof.Diagonal
