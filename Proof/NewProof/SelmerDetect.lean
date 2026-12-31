module

public import NewProof.SelmerCohomology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Inflation and detection on the kernel of the recorded finite quotient.
The two surjections have the same target but need not be related by a
map of their sources. -/

noncomputable section
namespace NewProof.Selmer

variable {R G Γ J X U : Type} [CommRing R] [Group G] [Group Γ] [Group J]
  [TopologicalSpace G] [TopologicalSpace Γ] [AddCommGroup X] [Module R X]
  [AddCommGroup U] [Module R U]

def inflated (q : G →* J) (hq : IsLocallyConstant (q : G → J)) (ρ : J →* (X ≃ₗ[R] X)) :
    Action R G where
  M := ModuleCat.of R X
  act := ρ.comp q
  lc x := hq.comp (fun j => ρ j x)

namespace Crossed
variable {q : G →* J} (f : Crossed R q X) (hq : IsLocallyConstant (q : G → J))

def representative : (inflated q hq f.act).cycles := ⟨f.val, f.lc, f.mul⟩
def classOf : (inflated q hq f.act).H1 := (inflated q hq f.act).cl (f.representative hq)

theorem zero_multiplication_iff (a : R) :
    a • f.classOf hq = 0 ↔ ∃ x, ∀ g, f.act (q g) x - x = a • f.val g := by
  unfold classOf
  rw [← map_smul, Action.zero_iff]
  rfl

/-- A vanishing reduction on the kernel gives an actual crossed
homomorphism on the common quotient. -/
lemma descend (onto : Function.Surjective q)
    (ρ : J →* (U ≃ₗ[R] U)) (red : X →ₗ[R] U)
    (adj : ∀ j x, red (f.act j x) = ρ j (red x))
    (deep : ∀ t : q.ker, red (f.val t.val) = 0) :
    ∃ d : J → U, (∀ g, d (q g) = red (f.val g)) ∧
      ∀ j k, d (j*k) = d j + ρ j (d k) := by
  choose s hs using fun j => onto j
  let d := fun j => red (f.val (s j))
  have agree (g : G) : d (q g) = red (f.val g) := by
    let t : q.ker := ⟨s (q g) * g⁻¹, by
      change q (s (q g) * g⁻¹) = 1
      rw [map_mul, map_inv, hs, mul_inv_cancel]⟩
    have eq : t.val*g = s (q g) := inv_mul_cancel_right _ _
    unfold d
    rw [← eq, f.translate, map_add, deep, zero_add]
  refine ⟨d, agree, ?_⟩
  intro j k
  obtain ⟨g,rfl⟩ := onto j
  obtain ⟨h,rfl⟩ := onto k
  rw [← map_mul, agree, f.mul, map_add, adj, agree, agree]

/-- The first paragraph of Lemma 10.5. U has width b+1. The inclusion
back to X multiplies by π^(W−b−1). The only cohomology bound used here
is on Γ, at the smaller coefficient width. -/
theorem kernel_detection (π : R) {b W : ℕ} (bw : b < W)
    (onto : Function.Surjective q) (r : Γ →* J)
    (hr : IsLocallyConstant (r : Γ → J)) (onto' : Function.Surjective r)
    (ρ : J →* (U ≃ₗ[R] U)) (red : X →ₗ[R] U) (inc : U →ₗ[R] X)
    (adj : ∀ j x, red (f.act j x) = ρ j (red x))
    (adj' : ∀ j u, inc (ρ j u) = f.act j (inc u))
    (composition : ∀ x, inc (red x) = π ^ (W-b-1) • x)
    (ann : ∀ c : (inflated r hr ρ).H1, π ^ b • c = 0)
    (live : π ^ (W-1) • f.classOf hq ≠ 0) :
    ∃ t : q.ker, red (f.val t.val) ≠ 0 := by
  by_contra! deep
  obtain ⟨d,hd,dh⟩ := f.descend onto ρ red adj deep
  let c : Crossed R r U :=
    ⟨ρ, d ∘ r, hr.comp d, fun u v => by
      simp only [Function.comp_apply, map_mul, dh]⟩
  obtain ⟨u,hu⟩ := (c.zero_multiplication_iff hr (π^b)).mp (ann (c.classOf hr))
  apply live
  apply (f.zero_multiplication_iff hq _).mpr
  refine ⟨inc u, fun g => ?_⟩
  obtain ⟨γ,hγ⟩ := onto' (q g)
  have eq : ρ (r γ) u - u = π ^ b • d (r γ) := hu γ
  rw [hγ, hd] at eq
  rw [← adj', ← map_sub, eq, map_smul, composition, ← mul_smul,
    ← pow_add, show b+(W-b-1) = W-1 by omega]

end Crossed
#print axioms Crossed.kernel_detection
end NewProof.Selmer
