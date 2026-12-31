module

public import NewProof.LocalInertiaModel
public import Mathlib.RingTheory.LocalRing.Quotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 9.2 at finite places away from p. For width w the depth
2t + w + e + 1 suffices, where πᵗ clears the saturated image of the
inertia coboundaries and πᵉ is divisible by the matrix rank. Both are
independent of the Frobenius matrix. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit IsLocalRing

variable {R ι G : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {H : Subgroup G} [H.Normal]
  {φ : G} {σ₀ : G →* GL ι R} {π q : R} {w t e : ℕ}

namespace Inertia
variable [IsAdicComplete (principalAdicIdeal π) R] [∀ n, Finite (PrincipalAdicQuotient π n)]

def generatorFamily (u : Unramified H φ) (hp : Irreducible π)
    (hi : IsAdic (principalAdicIdeal π)) (hs : Continuous σ₀)
    (ht : Clears π (boundary (restriction H σ₀)).range t)
    (hq : (Fintype.card ι:R)*q = π^e) (w : ℕ) :
    GeneratorFamily π w (cost w t e) (Fintype.card ι ^ 2 - 1) (gen H φ) σ₀ := by
  let L := Model.all π w t H φ σ₀
  let c := fun σ (h : σ ∈ L) => h.choose
  have hc (σ) (h : σ ∈ L) : (c σ h).rep = σ := h.choose_spec
  have h₀ : σ₀ ∈ L := Model.center hs
  refine {
    deep := by unfold cost; omega
    dense := dense u
    members := L
    center := h₀
    continuous := fun σ h => (hc σ h) ▸ (c σ h).cont
    det := fun σ h g => (hc σ h) ▸ (c σ h).det g
    congr := fun σ h i => (hc σ h) ▸ (c σ h).congr i
    L := fun σ h => (c σ h).directions
    dim := fun σ h => (c σ h).dim hp.ne_zero
    saturated := fun σ h => (c σ h).saturated
    cobound := ?_
    constant := fun σ h _ hr => ((c σ h).constant hp.ne_zero ht hr).trans
      ((c σ₀ h₀).constant hp.ne_zero ht hr).symm
    approximate := ?_
    correct := ?_ }
  · intro σ h B
    have hm := (c σ h).cobound B
    rwa [hc] at hm
  · intro σ h r z hz
    let a := max (cost w t e) (cost r t e)
    have ha : r ≤ a := (show r ≤ cost r t e by unfold cost; omega).trans (le_max_right _ _)
    have hm := (c σ h).step (r := r) u hp hi ht hq (le_max_left _ _) (le_max_right _ _) hz
    rw [hc] at hm
    exact ⟨a,ha,hm⟩
  · intro σ h a ha r hr z hz
    have hr' : cost r t e ≤ a := by unfold cost at *; omega
    have hm := (c σ h).step u hp hi ht hq ha hr' hz
    rwa [hc] at hm

theorem family (u : Unramified H φ) (hp : Irreducible π)
    (hi : IsAdic (principalAdicIdeal π)) (hs : Continuous σ₀)
    (ht : Clears π (boundary (restriction H σ₀)).range t)
    (hq : (Fintype.card ι:R)*q = π^e) (w : ℕ) :
    Nonempty (Family π w (cost w t e) (Fintype.card ι ^ 2 - 1) σ₀) := by
  let F := generatorFamily u hp hi hs ht hq w
  refine ⟨F.familyOfFinite hp.ne_zero hi ?_⟩
  intro σ h
  change σ ∈ Model.all π w t H φ σ₀ at h
  exact (h.choose : Model π w t H φ σ₀).finite hp.ne_zero

end Inertia

open Inertia NewProof.Local.Frame

variable [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

/-- One bound works for every continuous representation with inertia
integrally conjugate to A. Its determinant may vary across the centres.
Within each resulting family the determinant is fixed. -/
theorem fixed_inertia (u : Unramified H φ) (hp : Irreducible π)
    (hi : IsAdic (maximalIdeal R)) (w : ℕ) (A : H → GL ι R) :
    ∃ d, w ≤ d ∧ ∀ σ : G →* GL ι R, Continuous σ →
      (∃ U : GL ι R, ∀ i : H, σ i.val = U * A i * U⁻¹) →
      Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  have hπ : principalAdicIdeal π = maximalIdeal R := hp.maximalIdeal_eq.symm
  let : IsAdicComplete (principalAdicIdeal π) R := hπ.symm ▸ ‹IsAdicComplete _ R›
  let : ∀ n, Finite (PrincipalAdicQuotient π n) := fun n => by
    change Finite (R ⧸ principalAdicIdeal π ^ n)
    rw [hπ]
    exact finite_quotient_iff.mpr ⟨n,le_rfl⟩
  obtain ⟨t,ht⟩ := inertia_denominator hp.ne_zero A
  have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨e,b,hb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hp
  have he : (Fintype.card ι:R) * b⁻¹.val = π^e := by
    rw [hb,mul_right_comm,Units.mul_inv,one_mul]
  refine ⟨cost w t e,by unfold cost; omega,?_⟩
  rintro σ hs ⟨U,hU⟩
  let τ := representation U⁻¹ σ
  have hτ : Continuous τ := (continuous_const.mul hs).mul continuous_const
  have ha : restriction H τ = A := by
    funext i
    change U⁻¹ * σ i.val * (U⁻¹)⁻¹ = A i
    rw [hU,inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  rw [← ha] at ht
  obtain ⟨F⟩ := Inertia.family u hp (hπ.symm ▸ hi) hτ ht he w
  have hback : representation U τ = σ := by
    change representation U (representation U⁻¹ σ) = σ
    rw [← rep_product,mul_inv_cancel]
    ext g : 1
    change 1 * σ g * 1⁻¹ = σ g
    simp
  exact hback ▸ (show Nonempty (Family π w (cost w t e) (Fintype.card ι ^ 2 - 1)
    (representation U τ)) from ⟨F.conjugate U⟩)

theorem away_family (u : Unramified H φ) (hp : Irreducible π)
    (hi : IsAdic (maximalIdeal R)) (w : ℕ) (σ : G →* GL ι R) (hs : Continuous σ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  obtain ⟨d,hd,h⟩ := fixed_inertia u hp hi w (restriction H σ)
  exact ⟨d,hd,h σ hs ⟨1,fun i => by simp [restriction]⟩⟩

#print axioms Inertia.family
#print axioms fixed_inertia
#print axioms away_family
end NewProof.Local
