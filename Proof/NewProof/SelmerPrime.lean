module

public import NewProof.SelmerDetect
public import NewProof.SelmerPrimeIdeal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The simultaneous evaluation step in Lemma 10.5

The group J is the finite joint quotient. The two representation spaces
are arbitrary discrete coefficient modules. Their actions are required
to be trivial at the prescribed target, so that the two displayed
evaluation ideals are images of linear maps on cohomology.
-/

noncomputable section
namespace NewProof.Selmer
open IsDiscreteValuationRing IsLocalRing

variable {R G Γ J X Y U V : Type} [CommRing R]
  [Group G] [Group Γ] [Group J] [TopologicalSpace G] [TopologicalSpace Γ]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  {π : R} {W b B e : ℕ} {q : G →* J} {r : Γ →* J}

/-- The coefficient maps and one H¹ bound at the small width. -/
structure DetectionData (π : R) (W b : ℕ) (r : Γ →* J) (hr : IsLocallyConstant (r : Γ → J))
    (ρ : J →* (X ≃ₗ[R] X)) (U : Type) [AddCommGroup U] [Module R U] where
  small : J →* (U ≃ₗ[R] U)
  red : X →ₗ[R] U
  inc : U →ₗ[R] X
  reduction : ∀ j x, red (ρ j x) = small j (red x)
  inclusion : ∀ j u, inc (small j u) = ρ j (inc u)
  composition : ∀ x, inc (red x) = π ^ (W-b-1) • x
  killed : ∀ c : (inflated r hr small).H1, π ^ b • c = 0

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite J] [Finite X] [Finite Y]

/-- The Frobenius and the frame supplied by the theorem are common to
both ideals. A Chebotarev input for arbitrary finite images is applied
to the actual record in a semidirect product. -/
theorem prime_ideals {Place Frame : Type}
    (hπ : Irreducible π) {p : ℕ} [CharP (ResidueField R) p]
    (hp : p.Prime) (he : addVal R (p : R) = e) (high : b+B+e+1 ≤ W)
    (S : Finset Place) (Frob : Place → G → Prop)
    (cheb : ∀ (H : Type) [Group H] [Finite H] (h : G →* H),
      IsLocallyConstant (h : G → H) → ∀ g, ∃ v ∉ S, ∃ φ, Frob v φ ∧ h φ = h g)
    (hq : IsLocallyConstant (q : G → J)) (onto : Function.Surjective q)
    (hr : IsLocallyConstant (r : Γ → J)) (onto' : Function.Surjective r)
    (f : Crossed R q X) (d : Crossed R q Y)
    (A : Submodule R (inflated q hq f.act).H1) (D : Submodule R (inflated q hq d.act).H1)
    (hf : f.classOf hq ∈ A) (hd : d.classOf hq ∈ D)
    (live : π ^ (W-1) • f.classOf hq ≠ 0)
    (live' : π ^ (W-1) • d.classOf hq ≠ 0)
    (M : DetectionData π W b r hr f.act U) (N : DetectionData π W b r hr d.act V)
    (α : Frame → X →ₗ[R] Coeff π W) (β : Frame → Y →ₗ[R] Coeff π W)
    (frame : ∀ x y, M.red x ≠ 0 → N.red y ≠ 0 →
      ∃ g, trunc π (show b+B+1 ≤ W by omega) (α g x) ≠ 0 ∧
        trunc π (show b+B+1 ≤ W by omega) (β g y) ≠ 0)
    (target : Frame → J)
    (act : ∀ g x, f.act (target g) x = x)
    (act' : ∀ g y, d.act (target g) y = y) :
    ∃ g, ∃ v ∉ S, ∃ φ, Frob v φ ∧ q φ = target g ∧
      ∃ (triv : ∀ x, (inflated q hq f.act).act φ x = x)
        (triv' : ∀ y, (inflated q hq d.act).act φ y = y),
      ∃ u ≤ b+B+e, ∃ w ≤ b+B+e,
        A.map ((α g).comp ((inflated q hq f.act).eval φ triv)) = layer π u ⊤ ∧
        D.map ((β g).comp ((inflated q hq d.act).eval φ triv')) = layer π w ⊤ := by
  obtain ⟨x,hx⟩ := f.kernel_detection hq π (show b < W by omega) onto r hr onto'
    M.small M.red M.inc M.reduction M.inclusion M.composition M.killed live
  obtain ⟨y,hy⟩ := d.kernel_detection hq π (show b < W by omega) onto r hr onto'
    N.small N.red N.inc N.reduction N.inclusion N.composition N.killed live'
  obtain ⟨g,hg,hg'⟩ := frame _ _ hx hy
  obtain ⟨σ,hσ⟩ := onto (target g)
  have cost := two_dvd_ramification hπ hp he
  have h1 := double_visible hπ cost high _ hg
  have h2 := double_visible hπ cost high _ hg'
  have h0 : trunc π high (α g (f.val x.val)) ≠ 0 := fun hz => h1 (by rw [hz,smul_zero])
  let a := (trunc π high).toAddMonoidHom.comp (α g).toAddMonoidHom
  let c := (trunc π high).toAddMonoidHom.comp (β g).toAddMonoidHom
  obtain ⟨v,hv,φ,hφ,hqφ,ha,hc⟩ := f.select_prime d S Frob cheb hq a c x y h0 h2 σ
  have hj := hqφ.trans hσ
  have triv : ∀ x, (inflated q hq f.act).act φ x = x := by
    change ∀ u : X, f.act (q φ) u = u
    rw [hj]
    exact act g
  have triv' : ∀ y, (inflated q hq d.act).act φ y = y := by
    change ∀ u : Y, d.act (q φ) u = u
    rw [hj]
    exact act' g
  obtain ⟨u,hu,ideal⟩ := ideal_of_detected hπ high
    (A.map ((α g).comp ((inflated q hq f.act).eval φ triv))) (α g (f.val φ))
    ⟨f.classOf hq, hf, rfl⟩ ha
  obtain ⟨w,hw,ideal'⟩ := ideal_of_detected hπ high
    (D.map ((β g).comp ((inflated q hq d.act).eval φ triv'))) (β g (d.val φ))
    ⟨d.classOf hq, hd, rfl⟩ hc
  exact ⟨g,v,hv,φ,hφ,hj,triv,triv',u,hu,w,hw,ideal,ideal'⟩

#print axioms prime_ideals
end NewProof.Selmer
