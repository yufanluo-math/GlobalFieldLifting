module

public import NewProof.AuxTameMembers
public import NewProof.LocalRealize

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Family on the two-generator tame quotient

For every positive width w we use parameter depth s+w and obtain
a common correction depth 2s+w independent of q, x and y.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix Local LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {I R G : Type} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace R] [Finite (ResidueField R)]
    {φ τ : G} {π y : R} {s w p q : ℕ} {i j : I} {h : i ≠ j} {x : I → Rˣ}
    [IsAdicComplete (principalAdicIdeal π) R] {σ₀ : G →* GL I R}

def depth (s w : ℕ) := 2*s+w

def generators (u : PrimaryTame ⊥ φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (hw : 0 < w) (hx : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s)
    (hy : y ∈ maximalIdeal R) (hc : σ₀ ∈ members π (s+w) q x h y φ τ) :
    GeneratorFamily π w (depth s w) (Fintype.card I ^ 2 - 1) (gen φ τ) σ₀ := by
  let S := members π (s+w) q x h y φ τ
  let B := fun (σ : G →* GL I R) (hσ : σ ∈ S) => hσ.2.2.choose
  have spec (σ : G →* GL I R) (hσ : σ ∈ S) :
      σ φ = (B σ hσ).F ∧ σ τ = (B σ hσ).T := hσ.2.2.choose_spec
  have hd : 0 < s+w := by omega
  have hs : s < s+w := by omega
  have move (σ : G →* GL I R) (hσ : σ ∈ S) (a r : ℕ) (ha : depth s w ≤ a) (hr : 2*s+r ≤ a)
      (z : Cochain Bool I R) (hz : z ∈ (B σ hσ).L s) :
      ∃ τ' ∈ S, CorrectsOn π a r (gen φ τ) z σ τ' :=
    correct_from_box u hπ hi hp hd hy _ (spec σ hσ).1 (spec σ hσ).2
      (by unfold depth at ha; omega) hr z hz
  refine {
    deep := by unfold depth; omega
    dense := dense u
    members := S
    center := hc
    continuous := fun _ hσ => hσ.1
    det := fun _ hσ g => (hσ.2.1 g).trans (hc.2.1 g).symm
    congr := ?_
    L := fun σ hσ => (B σ hσ).L s
    dim := fun σ hσ => rotated_rank _ ((B σ hσ).gap hπ hs hx) (pow_ne_zero s hπ.ne_zero) h _
    saturated := fun σ hσ => rotated_saturated _ ((B σ hσ).gap hπ hs hx)
      (pow_ne_zero s hπ.ne_zero) hπ.ne_zero
    cobound := fun σ hσ => coord_cob _ s (spec σ hσ).1 (spec σ hσ).2
    constant := ?_
    approximate := ?_
    correct := fun σ hσ a ha r hr => move σ hσ a r ha (by unfold depth at ha; omega) }
  · intro σ hσ b
    cases b
    · rw [gen,(spec σ hσ).1,(spec σ₀ hc).1]
      apply red_weaken (by omega : w ≤ s+w)
      exact (B σ hσ).nearF.trans (B σ₀ hc).nearF.symm
    · rw [gen,(spec σ hσ).2,(spec σ₀ hc).2]
      apply red_weaken (by omega : w ≤ s+w)
      exact (B σ hσ).nearT.trans (B σ₀ hc).nearT.symm
  · intro σ hσ r hr
    have ht : s+r ≤ s+w := by omega
    exact ((B σ hσ).constant hπ.ne_zero ht).trans ((B σ₀ hc).constant hπ.ne_zero ht).symm
  · intro σ hσ r z hz
    refine ⟨depth s w + r, by omega, move σ hσ _ r (by omega) ?_ z hz⟩
    unfold depth
    omega

variable [IsTopologicalRing R]

theorem primary_family (u : PrimaryTame ⊥ φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (hw : 0 < w) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (q:R) * (x j : R))
    (hx : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s)
    (hy : y ∈ maximalIdeal R) :
    ∃ (σ₀ : G →* GL I R)
      (F : Family π w (depth s w) (Fintype.card I ^ 2 - 1) σ₀),
      σ₀ φ = X x ∧ σ₀ τ = Y h y ∧ (∀ g, GeneralLinearGroup.det (σ₀ g) = 1) ∧
      ∀ r ≤ w, modCochain π r '' ((fun z => z ∘ gen φ τ) '' (F.lattice.Z : Set (Cochain G I R))) =
        modCochain π r '' (tangent (π^s) x h y : Set (Cochain Bool I R)) := by
  obtain ⟨σ,hσ,hF,hT⟩ := member_of_box u hπ hi hp (by omega : 0 < s+w) hy
    (Box.center π (s+w) h y hd hr)
  let D := generators u hπ hi hp hw hx hy hσ
  obtain ⟨F,_,he⟩ := D.realize hπ.ne_zero hi
  refine ⟨σ,F,?_,?_,hσ.2.1,?_⟩
  · simpa only [Box.center,Box.F,one_mul,inv_one,mul_one] using hF
  · simpa only [Box.center,Box.T,one_mul,inv_one,mul_one] using hT
  · intro r hl
    rw [he]
    exact hσ.2.2.choose.constant hπ.ne_zero (show s+r ≤ s+w by omega)

#print axioms generators
#print axioms primary_family
end NewProof.AuxTame
