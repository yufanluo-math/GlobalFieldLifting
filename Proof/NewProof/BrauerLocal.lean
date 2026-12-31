module

public import NewProof.Sites
public import NewProof.CentralAction
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
Cochain formulations of the standard arithmetic inputs used in the
proof of (5.4). The group G represents the absolute Galois group.
An element of the decomposition subgroup is a group element together
with its membership proof. A prime may have many frames. The predicate
for unramified cochains is invariance on inertia cosets in each slot.
-/
noncomputable section
namespace NewProof.Moving
open Finset

variable {G P B Γ : Type} [Group G] [TopologicalSpace G] [Group Γ]
variable {m p : ℕ}

structure TwoCocycle (ε : G →* (ZMod m)ˣ) (c : G → G → ZMod m) : Prop where
  lc : IsLocallyConstant (fun z : G × G => c z.1 z.2)
  left : ∀ g, c 1 g = 0
  right : ∀ g, c g 1 = 0
  assoc : ∀ g h k, c g h + c (g*h) k = (ε g : ZMod m) * c h k + c g (h*k)

variable (X : Sites G P B) (ε : G →* (ZMod m)ˣ)

/-- The sign agrees with the obstruction to making a set section a homomorphism. -/
def LocalSplit (c : G → G → ZMod m) (r : B) : Prop :=
  ∃ z : X.decomp r → ZMod m, IsLocallyConstant z ∧
    ∀ u v : X.decomp r, z (u*v) = z u + (ε u : ZMod m)*z v + c u v

/-- The local invariant on H²(K_v, μ_m), its injectivity, the global
sum formula, and vanishing for a class inflated from the procyclic
unramified quotient. In the last clause S contains the infinite primes.
These are inputs, explicitly separated from the finite module argument. -/
structure BrauerInput (S : Finset P) where
  inv : (G → G → ZMod m) → P → ZMod m
  localZero : ∀ c, TwoCocycle ε c → ∀ r, inv c (X.prime r) = 0 ↔ LocalSplit X ε c r
  globalSum : ∀ c, TwoCocycle ε c →
    ∃ T : Finset P, (∀ v ∉ T, inv c v = 0) ∧ ∑ v ∈ T, inv c v = 0
  unramified : ∀ c, TwoCocycle ε c → ∀ r, X.prime r ∉ S →
    (∀ t ∈ X.inertia r, ε t = 1) →
    (∀ g ∈ X.decomp r, ∀ h ∈ X.decomp r, ∀ u ∈ X.inertia r, ∀ v ∈ X.inertia r,
      c (g*u) (h*v) = c g h) → inv c (X.prime r) = 0

/-- The p-tame relation at a prime of norm q not above p, for the
given generator and arithmetic Frobenius. -/
def TameRelation (p : ℕ) (r : B) (q : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → ∀ f : X.decomp r →* H,
    IsLocallyConstant (f : X.decomp r → H) →
    f ⟨X.φ r, X.φmem r⟩ * f ⟨X.τ r, (X.ile r) (X.τmem r)⟩ =
      f ⟨X.τ r, (X.ile r) (X.τmem r)⟩ ^ q * f ⟨X.φ r, X.φmem r⟩

variable {X ε} {S : Finset P}

theorem BrauerInput.at_last (br : BrauerInput X ε S) {c : G → G → ZMod m} (hc : TwoCocycle ε c)
    (r : B) (h : ∀ v, v ≠ X.prime r → br.inv c v = 0) : LocalSplit X ε c r := by
  apply (br.localZero c hc r).mp
  obtain ⟨T,outside,zero⟩ := br.globalSum c hc
  rw [sum_eq_single (X.prime r) (fun v _ hv => h v hv) (outside _)] at zero
  exact zero

/-- Local constancy of a function of two locally constant inputs,
without a topology on either finite target. -/
theorem lc_pair {Y A D E : Type*} [TopologicalSpace Y] {f : Y → A} {g : Y → D}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (combine : A → D → E) :
    IsLocallyConstant (fun y => combine (f y) (g y)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [hf.eventually_eq y, hg.eventually_eq y] with z h₁ h₂
  exact congrArg₂ combine h₁ h₂

variable {A : Type} [CommRing A] {σ : G →* Γ}

structure Crossed (σ : G →* Γ) (d : G → Row Γ A) : Prop where
  lc : IsLocallyConstant d
  add : ∀ g h, d (g*h) = d g + reg (σ g) (d h)

theorem Crossed.one {d : G → Row Γ A} (h : Crossed σ d) : d 1 = 0 := by
  have e := h.add 1 1
  rw [one_mul,map_one,reg_one] at e
  exact add_left_cancel ((add_zero _).trans e).symm

variable [Fintype Γ] [LinearOrder Γ] {χ : Γ →* (ZMod m)ˣ} {b : Form Γ (ZMod m)}

def centralDefect (χ : Γ →* (ZMod m)ˣ) (b : Form Γ (ZMod m)) (σ : G →* Γ)
    (d : G → Row Γ (ZMod m)) (g h : G) :=
  correction χ b (σ g) (d h) + b (d g) (reg (σ g) (d h))

variable {d : G → Row Γ (ZMod m)}

theorem defect_cocycle (hb : Compatible χ b) (hs : IsLocallyConstant (σ : G → Γ))
    (hd : Crossed σ d) : TwoCocycle (χ.comp σ) (centralDefect χ b σ d) where
  lc := by
    have h := lc_pair (hs.comp_continuous (continuous_fst : Continuous (Prod.fst : G × G → G)))
      (hd.lc.comp_continuous continuous_fst) Prod.mk
    exact lc_pair h (hd.lc.comp_continuous continuous_snd)
      (fun a x => correction χ b a.1 x + b a.2 (reg a.1 x))
  left g := by
    rw [centralDefect,map_one,correction_one hb,hd.one,map_zero,LinearMap.zero_apply,add_zero]
  right g := by
    simp [centralDefect,hd.one,correction]
  assoc g h k := by
    simp only [centralDefect,MonoidHom.comp_apply,hd.add, map_mul σ, correction_mul hb,
      polarize hb, map_add, LinearMap.add_apply,reg_mul]
    ring

theorem defect_unramified (br : BrauerInput X (χ.comp σ) S) (hb : Compatible χ b)
    (hs : IsLocallyConstant (σ : G → Γ)) (hd : Crossed σ d)
    (r : B) (hr : X.prime r ∉ S) (su : ∀ t ∈ X.inertia r, σ t = 1)
    (du : ∀ t ∈ X.inertia r, d t = 0) :
    br.inv (centralDefect χ b σ d) (X.prime r) = 0 := by
  apply br.unramified _ (defect_cocycle hb hs hd) r hr
  · intro t ht; rw [MonoidHom.comp_apply,su t ht,map_one]
  · intro g _ h _ u hu v hv
    simp only [centralDefect,map_mul,su u hu,mul_one,hd.add,du u hu,du v hv,map_zero,add_zero]

#print axioms defect_cocycle
#print axioms defect_unramified
end NewProof.Moving
end
