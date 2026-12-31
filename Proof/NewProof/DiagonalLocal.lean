module

public import NewProof.DiagonalBasis
public import NewProof.DiagonalDual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The marked subgroup of the full joint image

The auxiliary coordinate is abelian and may be the pair consisting of
the full determinant and the cyclotomic coordinate. Local diagonal
conditions are stated in their original bases.
-/
noncomputable section
namespace NewProof.Diagonal
open Graded Matrix
variable {n J R S Δ : Type*} [Fintype n] [DecidableEq n] [Group J]
    [CommRing R] [CommRing S] [CommGroup Δ]
    {P : J →* GL n R} {δ : J →* Δ} {π : R} {u : Rˣ} {z : Δ}

def marked (P : J →* GL n R) (δ : J →* Δ) (π : R) (z : Δ) : Subgroup J :=
  (principal (Ideal.span {π}) 1).comap P ⊓ (Subgroup.zpowers z).comap δ

instance marked_normal : (marked P δ π z).Normal := by
  unfold marked principal
  infer_instance

structure JointImage (P : J →* GL n R) (δ : J →* Δ) (π : R) : Prop where
  separate : ∀ g h, P g = P h → δ g = δ h → g = h
  det_one : ∀ g, δ g = 1 → GeneralLinearGroup.det (P g) = 1
  special : ∀ A ∈ principalSL π, ∃ g, P g = A ∧ δ g = 1

theorem marked_generated {y : J} (hy : y ∈ marked P δ π z) (hd : δ y = z) :
    marked P δ π z = depthGroup P δ π 1 ⊔ Subgroup.zpowers y := by
  apply le_antisymm
  · intro g hg
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hg.2
    have hk : g * (y^m)⁻¹ ∈ depthGroup P δ π 1 :=
      ⟨((marked P δ π z).mul_mem hg ((marked P δ π z).inv_mem
        ((marked P δ π z).zpow_mem hy m))).1,
        show δ (g * (y^m)⁻¹) = 1 by simp [hd,hm]⟩
    have he := (depthGroup P δ π 1 ⊔ Subgroup.zpowers y).mul_mem
      (show g * (y^m)⁻¹ ∈ depthGroup P δ π 1 ⊔ Subgroup.zpowers y from (show depthGroup P δ π 1 ≤ _ from le_sup_left) hk) (show y^m ∈ depthGroup P δ π 1 ⊔ Subgroup.zpowers y from (show Subgroup.zpowers y ≤ _ from le_sup_right) ((Subgroup.zpowers y).zpow_mem (Subgroup.mem_zpowers y) m))
    simpa using he
  · apply sup_le _ (Subgroup.zpowers_le.mpr hy)
    intro g hg
    exact ⟨hg.1,show δ g ∈ Subgroup.zpowers z by rw [show δ g = 1 from hg.2]; exact Subgroup.one_mem _⟩

theorem JointImage.restrict (h : JointImage P δ π) (hu : u.val = 1+π)
    (hm : ∀ i, ∃ y : marked P δ π z, P y.val = marker i u ∧ δ y.val = z) :
    MarkedImage (P.comp (marked P δ π z).subtype) (δ.comp (marked P δ π z).subtype) π u z where
  separate := fun _ _ h₁ h₂ => Subtype.ext (h.separate _ _ h₁ h₂)
  principal := fun x => x.prop.1
  cyclic := fun x => x.prop.2
  det_one := fun g => h.det_one g.val
  special := by
    intro A hA
    obtain ⟨g,hg,hd⟩ := h.special A hA
    have hm' : g ∈ marked P δ π z :=
      ⟨show P g ∈ principal _ _ by rw [hg]; exact hA.1,
        show δ g ∈ Subgroup.zpowers z by rw [hd]; exact Subgroup.one_mem _⟩
    exact ⟨⟨g,hm'⟩,hg,hd⟩
  unit := hu
  marks := hm

variable {p : ℕ} {q : R →+* S} {η : J → Dual n S p}

/-- The inertia evaluation against all permitted diagonal Frobenius
values, after the fixed-Frobenius formula for the local cup product. -/
def AtPrime (P : J →* GL n R) (δ : J →* Δ) (π : R) (u : Rˣ) (z : Δ) (q : R →+* S)
    (η : J → Dual n S p) (i : n) : Prop :=
  ∃ (τ : J) (g : GL n R), g ∈ principal (Ideal.span {π}) 1 ∧
    P τ = g * marker i u * g⁻¹ ∧ δ τ = z ∧
    ∀ D : sl n S, (∀ a b, a ≠ b → D.val a b = 0) →
      η τ (slConj (GeneralLinearGroup.map q g) D) = 0

theorem JointImage.standard_test (h : JointImage P δ π) (hu : u.val = 1+π)
    {f : J → Matrix n n S}
    (hf : Crossed (((GeneralLinearGroup.map q).comp P).comp (marked P δ π z).subtype)
      (fun x => f x.val)) (i : n)
    (ht : ∃ (τ : J) (g : GL n R), g ∈ principal (Ideal.span {π}) 1 ∧
      P τ = g * marker i u * g⁻¹ ∧ δ τ = z ∧
      ∀ j l, ad (GeneralLinearGroup.map q g)⁻¹ (f τ) j j =
        ad (GeneralLinearGroup.map q g)⁻¹ (f τ) l l) :
    ∃ y : marked P δ π z, P y.val = marker i u ∧ δ y.val = z ∧
      ∀ j l, f y.val j j = f y.val l l := by
  let H := marked P δ π z
  obtain ⟨τ,g,hg,hτ,hδ,ht⟩ := ht
  have hτm : τ ∈ H := by
    constructor
    · change P τ ∈ principal _ _
      rw [hτ]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (marker_principal hu i))
        (Subgroup.inv_mem _ hg)
    · change δ τ ∈ Subgroup.zpowers z
      rw [hδ]; exact Subgroup.mem_zpowers z
  have hB := correctBasis_mem i hg
  obtain ⟨a,ha,ha'⟩ := h.special _ hB
  have ham : a ∈ H := ⟨show P a ∈ principal _ _ by rw [ha]; exact hB.1,
    show δ a ∈ Subgroup.zpowers z by rw [ha']; exact Subgroup.one_mem _⟩
  let x : H := ⟨a,ham⟩
  let t : H := ⟨τ,hτm⟩
  let y := x⁻¹*t*x
  have hy : P y.val = marker i u := by
    change P (a⁻¹*τ*a) = _
    rw [map_mul,map_mul,map_inv,ha,hτ,correctBasis_conj]
  have hy' : δ y.val = z := by
    change δ (a⁻¹*τ*a) = z
    simp [ha',hδ]
  refine ⟨y,hy,hy',?_⟩
  exact Crossed.local_test (P := P.comp H.subtype) (q := q)
    (f := fun b : H => f b.val) hf (x := x) (y := y) (τ := t) (g := g) (i := i)
    (u := u) ha hy (by unfold y; group) ht

variable {k : Type*} [Field k] [Finite k] [Fact p.Prime] [Algebra (ZMod p) k] {w : ℕ}
    {r : R →+* Level k w} {ξ : J → Dual n (Level k w) p}

theorem AtPrime.diagonal {i : n} (ht : AtPrime P δ π u z r ξ i)
    {f : J → Matrix n n (Level k w)} {hw : 0 < w} (he : ∀ g, encode p hw (f g) = ξ g) :
    ∃ (τ : J) (g : GL n R), g ∈ principal (Ideal.span {π}) 1 ∧
      P τ = g * marker i u * g⁻¹ ∧ δ τ = z ∧
      ∀ j l, ad (GeneralLinearGroup.map r g)⁻¹ (f τ) j j =
        ad (GeneralLinearGroup.map r g)⁻¹ (f τ) l l := by
  obtain ⟨τ,g,hg,hτ,hδ,h⟩ := ht
  refine ⟨τ,g,hg,hτ,hδ,PairZero.equal (hw := hw) (p := p) ?_⟩
  intro D hd hz
  let d : sl n (Level k w) := ⟨D,hz⟩
  change encode p hw (ad (GeneralLinearGroup.map r g)⁻¹ (f τ)) d = 0
  rw [encode_conjugate,inv_inv,he]
  exact h d hd

#print axioms AtPrime.diagonal
#print axioms JointImage.standard_test
end NewProof.Diagonal
