module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Two detections in a single finite quotient

There is a short alternative to counting the two bad subsets of the
fibre. First make the first coordinate nonzero. If necessary translate
once or twice by a kernel element whose second coordinate has nonzero
double. The two choices cannot both kill the first coordinate.
-/

noncomputable section
namespace NewProof.Selmer

variable {G J X Y : Type} [Group G] [Group J] [AddCommGroup X] [AddCommGroup Y]

/-- No independence of the two restriction images and no assumption
about the order of the kernel group are used. -/
lemma two_translates (q : G →* J) (f : G → X) (d : G → Y)
    (addF : ∀ t : q.ker, ∀ g, f (t.val*g) = f t.val + f g)
    (addD : ∀ t : q.ker, ∀ g, d (t.val*g) = d t.val + d g)
    (x y : q.ker) (hx : f x.val ≠ 0) (hy : 2 • d y.val ≠ 0) (σ : G) :
    ∃ g, q g = q σ ∧ f g ≠ 0 ∧ d g ≠ 0 := by
  have same (t : q.ker) (g : G) : q (t.val*g) = q g := by
    rw [map_mul, show q t.val = 1 from t.property, one_mul]
  have first : ∃ g, q g = q σ ∧ f g ≠ 0 := by
    by_cases h : f σ = 0
    · refine ⟨x.val*σ, same x σ, ?_⟩
      rwa [addF x, h, add_zero]
    · exact ⟨σ,rfl,h⟩
  obtain ⟨g,hg,hf⟩ := first
  by_cases hd : d g = 0
  · by_cases h : f (y.val*g) = 0
    · refine ⟨y.val*(y.val*g), (same _ _).trans ((same _ _).trans hg), ?_, ?_⟩
      · rw [addF y, h, add_zero]
        intro hz
        rw [addF y, hz, zero_add] at h
        exact hf h
      · rwa [addD y, addD y, hd, add_zero, ← two_nsmul]
    · refine ⟨y.val*g, (same _ _).trans hg, h, ?_⟩
      rw [addD y, hd, add_zero]
      exact fun hz => hy (by rw [hz, smul_zero])
  · exact ⟨g,hg,hf,hd⟩

variable {R : Type} [CommRing R] [Module R X] [Module R Y] [TopologicalSpace G]

/-- A locally constant crossed homomorphism with action through q. -/
structure Crossed (R : Type) [CommRing R] (q : G →* J) (X : Type) [AddCommGroup X]
    [Module R X] where
  act : J →* (X ≃ₗ[R] X)
  val : G → X
  lc : IsLocallyConstant val
  mul : ∀ g h, val (g*h) = val g + act (q g) (val h)

namespace Crossed
variable {q : G →* J} (f : Crossed R q X) (d : Crossed R q Y)

theorem translate (t : q.ker) (g : G) :
    f.val (t.val*g) = f.val t.val + f.val g := by
  rw [f.mul, show q t.val = 1 from t.property, map_one]
  rfl

def jointAction : J →* MulAut (Multiplicative (X × Y)) where
  toFun j :=
    { toFun := fun z => Multiplicative.ofAdd (f.act j z.toAdd.1, d.act j z.toAdd.2)
      invFun := fun z => Multiplicative.ofAdd ((f.act j).symm z.toAdd.1, (d.act j).symm z.toAdd.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      map_mul' := fun z w => by
        exact Prod.ext (map_add (f.act j) z.toAdd.1 w.toAdd.1)
          (map_add (d.act j) z.toAdd.2 w.toAdd.2) }
  map_one' := by
    apply MulEquiv.ext
    intro z
    change (f.act 1 z.toAdd.1, d.act 1 z.toAdd.2) = z.toAdd
    rw [map_one, map_one]
    rfl
  map_mul' j k := by
    apply MulEquiv.ext
    intro z
    change (f.act (j*k) z.toAdd.1, d.act (j*k) z.toAdd.2) =
      (f.act j (f.act k z.toAdd.1), d.act j (d.act k z.toAdd.2))
    rw [map_mul, map_mul]
    rfl

abbrev Joint := SemidirectProduct (Multiplicative (X × Y)) J (jointAction f d)

def record : G →* Joint f d :=
  MonoidHom.mk' (fun g => ⟨Multiplicative.ofAdd (f.val g,d.val g),q g⟩) (fun g h =>
    SemidirectProduct.ext (Prod.ext (f.mul g h) (d.mul g h)) (map_mul q g h))

lemma record_lc (hq : IsLocallyConstant (q : G → J)) :
    IsLocallyConstant (record f d : G → Joint f d) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [f.lc.eventually_eq g, d.lc.eventually_eq g, hq.eventually_eq g]
    with h h₁ h₂ h₃
  exact SemidirectProduct.ext (Prod.ext h₁ h₂) h₃

lemma record_finite [Finite J] [Finite X] [Finite Y] : Finite (Joint f d) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- Chebotarev is supplied only for an arbitrary single finite image
of G, in the form of a prime above a place outside the exclusion set.
Taking the joint record ensures the two readings use the same prime. -/
theorem select_prime [Finite J] [Finite X] [Finite Y]
    {U D Place : Type} [AddCommGroup U] [AddCommGroup D]
    (S : Finset Place) (Frob : Place → G → Prop)
    (cheb : ∀ (H : Type) [Group H] [Finite H] (h : G →* H),
      IsLocallyConstant (h : G → H) → ∀ g, ∃ v ∉ S, ∃ φ, Frob v φ ∧ h φ = h g)
    (hq : IsLocallyConstant (q : G → J))
    (s : X →+ U) (t : Y →+ D) (x y : q.ker)
    (hx : s (f.val x.val) ≠ 0) (hy : 2 • t (d.val y.val) ≠ 0) (σ : G) :
    ∃ v ∉ S, ∃ φ, Frob v φ ∧ q φ = q σ ∧ s (f.val φ) ≠ 0 ∧ t (d.val φ) ≠ 0 := by
  obtain ⟨g,hg,hs,ht⟩ := two_translates q (s ∘ f.val) (t ∘ d.val)
    (fun a b => by simp only [Function.comp_apply, f.translate, map_add])
    (fun a b => by simp only [Function.comp_apply, d.translate, map_add]) x y hx hy σ
  have : Finite (Joint f d) := record_finite f d
  obtain ⟨v,hv,φ,hφ,he⟩ := cheb (Joint f d) (record f d) (record_lc f d hq) g
  have qeq : q φ = q g := congrArg SemidirectProduct.right he
  have feq : f.val φ = f.val g := congrArg (fun z => z.left.toAdd.1) he
  have deq : d.val φ = d.val g := congrArg (fun z => z.left.toAdd.2) he
  refine ⟨v,hv,φ,hφ,qeq.trans hg,?_,?_⟩
  · rw [feq]
    exact hs
  · rw [deq]
    exact ht

end Crossed

#print axioms two_translates
#print axioms Crossed.select_prime
end NewProof.Selmer
