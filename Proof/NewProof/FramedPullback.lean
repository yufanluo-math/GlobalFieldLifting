module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Pulling an Artin target back to the original residue field

For a representation reducing to the prescribed matrices over a smaller
residue field, both the matrices and their inverses have entries in
the pullback ring. This allows the representing property to be used
even when the coefficient extension enlarges the residue field.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing
variable {A B k L G n : Type*} [CommRing A] [CommRing B] [Field k] [Field L]
    [Group G] [Fintype n] [DecidableEq n]

def smaller (r : A →+* L) (i : k →+* L) : Subring (A × k) :=
  (r.comp (RingHom.fst A k)).eqLocus (i.comp (RingHom.snd A k))

namespace smaller
variable (r : A →+* L) (i : k →+* L)

def first : smaller r i →+* A := (RingHom.fst A k).comp (smaller r i).subtype
def second : smaller r i →+* k := (RingHom.snd A k).comp (smaller r i).subtype

theorem square (x : smaller r i) : r (first r i x) = i (second r i x) := x.prop

theorem injective : Function.Injective (first r i) := by
  intro x y h
  have he : second r i x = second r i y := i.injective (by rw [← square,← square,h])
  exact Subtype.ext (Prod.ext h he)

theorem surjective (hr : Function.Surjective r) : Function.Surjective (second r i) := by
  intro x
  obtain ⟨a,ha⟩ := hr (i x)
  exact ⟨⟨(a,x),ha⟩,rfl⟩

def pair (f : B →+* A) (g : B →+* k) (h : r.comp f = i.comp g) :
    B →+* smaller r i := (f.prod g).codRestrict _ (fun x => DFunLike.congr_fun h x)

theorem local_of_first {x : smaller r i} (hx : IsUnit (first r i x)) : IsUnit x := by
  let u := hx.unit
  have hu : u.val = first r i x := rfl
  have he : i (second r i x) ≠ 0 := (square r i x) ▸ (hx.map r).ne_zero
  have hm : r u⁻¹.val = i (second r i x)⁻¹ := by
    rw [map_inv₀]
    apply eq_inv_of_mul_eq_one_left
    rw [← square,← hu,← map_mul,Units.inv_mul,map_one]
  let y : smaller r i := ⟨(u⁻¹.val,(second r i x)⁻¹),hm⟩
  apply IsUnit.of_mul_eq_one y
  apply injective r i
  rw [map_mul,map_one,← hu]
  exact u.val_inv

theorem local_ring [IsLocalRing A] : IsLocalRing (smaller r i) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases isUnit_or_isUnit_one_sub_self (first r i x) with h|h
  · exact Or.inl (local_of_first r i h)
  · exact Or.inr (local_of_first r i (by rw [map_sub,map_one];exact h))

theorem artinian [Finite A] : IsArtinianRing (smaller r i) := by
  let : Finite (smaller r i) := Finite.of_injective _ (injective r i)
  infer_instance

theorem matrix_injective : Function.Injective (first r i).mapMatrix
    (α := Matrix n n (smaller r i)) := by
  intro X Y h
  exact Matrix.ext fun a b => injective r i (congrArg (fun M => M a b) h)

theorem gl_injective : Function.Injective (GeneralLinearGroup.map (n := n) (first r i)) := by
  intro X Y h
  exact Units.ext (matrix_injective r i (congrArg Units.val h))

theorem lift_matrix (X : GL n A) (Y : GL n k)
    (h : GeneralLinearGroup.map r X = GeneralLinearGroup.map i Y) :
    ∃ Z : GL n (smaller r i), GeneralLinearGroup.map (first r i) Z = X ∧
      GeneralLinearGroup.map (second r i) Z = Y := by
  let M : Matrix n n (smaller r i) :=
    Matrix.of fun a b => ⟨(X.val a b,Y.val a b),(GeneralLinearGroup.ext_iff _ _).mp h a b⟩
  have hm : (first r i).mapMatrix M = X.val := rfl
  have hu : IsUnit M.det := local_of_first r i (by
    rw [RingHom.map_det,hm]
    exact (GeneralLinearGroup.det X).isUnit)
  exact ⟨GeneralLinearGroup.mk'' M hu,Units.ext rfl,Units.ext rfl⟩

theorem lift_representation (ρ : G →* GL n A) (β : G →* GL n k)
    (h : (GeneralLinearGroup.map r).comp ρ = (GeneralLinearGroup.map i).comp β) :
    ∃ σ : G →* GL n (smaller r i), (GeneralLinearGroup.map (first r i)).comp σ = ρ ∧
      (GeneralLinearGroup.map (second r i)).comp σ = β := by
  choose F hF hB using fun g => lift_matrix r i (ρ g) (β g) (DFunLike.congr_fun h g)
  have h₁ : F 1 = 1 := gl_injective r i (by rw [hF,map_one,map_one])
  have hm (x y : G) : F (x*y) = F x * F y :=
    gl_injective r i (by rw [hF,map_mul,map_mul,hF,hF])
  exact ⟨⟨⟨F,h₁⟩,hm⟩,MonoidHom.ext hF,MonoidHom.ext hB⟩

end smaller

theorem continuous_of_discrete_injective {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [DiscreteTopology Z]
    {f : X → Y} {g : Y → Z} (hg : Function.Injective g) (hc : Continuous (g ∘ f)) :
    Continuous f := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [hc.continuousAt.eventually (isOpen_discrete {g (f x)} |>.mem_nhds rfl)]
    with y hy
  exact hg hy

#print axioms smaller.lift_representation
end NewProof.Framed
