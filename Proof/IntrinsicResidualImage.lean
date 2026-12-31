module

public import ContinuousIntegralCocycles433

@[expose] public section


/-! The residual image of integral continuous H¹ is its quotient by the
reduction parameter. Continuity of a divided cocycle uses the compact
Hausdorff lattice, with no choice of generators. -/

noncomputable section

namespace LiftingAudit

open ContinuousIntegralCocycles

set_option quotPrecheck false

variable {R V G : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul R V]
  (v : G →* V ≃ₗ[R] V) (hv : Continuous (fun x : G × V => v x.1 x.2))

local notation "Z" => cocycles R G V v

def continuousCocycleBoundary : V →ₗ[R] Z where
  toFun := boundary R G V v hv
  map_add' x y := by
    apply Subtype.ext
    ext g
    change v g (x + y) - (x + y) = (v g x - x) + (v g y - y)
    rw [map_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    ext g
    change v g (a • x) - a • x = a • (v g x - x)
    rw [map_smul, smul_sub]

local notation "d" => continuousCocycleBoundary v hv

variable (a : R)

local notation "I" => LinearMap.range (a • (LinearMap.id : V →ₗ[R] V))
local notation "Q" => V ⧸ I
local notation "q" => (I).mkQ
local notation "B" => LinearMap.range d
local notation "H¹" => Z ⧸ B

def continuousCocycleReduction : Z →ₗ[R] (G → Q) where
  toFun f g := q (f.val g)
  map_add' f₁ f₂ := funext fun g => map_add q (f₁.val g) (f₂.val g)
  map_smul' t f := funext fun g => map_smul q t (f.val g)

local notation "r" => continuousCocycleReduction v a
local notation "Br" => LinearMap.range ((r).comp d)
local notation "Hr" => (G → Q) ⧸ Br

def continuousH1Reduction : H¹ →ₗ[R] Hr :=
  (B).liftQ ((Br).mkQ.comp r) (by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)

variable [IsDomain R] [Module.IsTorsionFree R V] [CompactSpace V] [T2Space V]

theorem continuousH1Reduction_ker (ha : a ≠ 0) :
    LinearMap.ker (continuousH1Reduction v hv a) =
      LinearMap.range (a • (LinearMap.id : H¹ →ₗ[R] H¹)) := by
  ext u
  obtain ⟨f, rfl⟩ := (B).mkQ_surjective u
  change (Br).mkQ (r f) = 0 ↔ ∃ x : H¹, a • x = (B).mkQ f
  rw [show (Br).mkQ (r f) = 0 ↔ r f ∈ Br from Submodule.Quotient.mk_eq_zero _]
  constructor
  · rintro ⟨x, hx⟩
    let f₀ := f - d x
    have hd (g : G) : ∃ y : V, a • y = f₀.val g := by
      have h : q ((d x).val g) = q (f.val g) := congrFun hx g
      have hred : q (f₀.val g) = 0 := by
        change q (f.val g - (d x).val g) = 0
        rw [map_sub, h, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp hred
    let c := divided R G V v a ha f₀ hd
    have he : a • c = f₀ := by
      apply Subtype.ext
      ext g
      exact divided_spec R G V v a ha f₀ hd g
    refine ⟨(B).mkQ c, ?_⟩
    rw [← map_smul, he, show f₀ = f - d x by rfl, map_sub,
      show (B).mkQ (d x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩, sub_zero]
  · rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := (B).mkQ_surjective u
    rw [← map_smul] at hu
    have hz : a • z - f ∈ B := (Submodule.Quotient.mk_eq_zero _).mp
      ((map_sub (B).mkQ (a • z) f).trans (sub_eq_zero.mpr hu))
    obtain ⟨x, hx⟩ := hz
    refine ⟨-x, ?_⟩
    ext g
    have hred : q (a • z.val g) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨z.val g, rfl⟩
    have he := congrArg (fun y : Z => q (y.val g)) hx
    change q ((d x).val g) = q (a • z.val g - f.val g) at he
    rw [map_sub, hred, zero_sub] at he
    change q ((d (-x)).val g) = q (f.val g)
    rw [map_neg]
    change q (-((d x).val g)) = _
    rw [map_neg, he, neg_neg]

def continuousH1ResidueEquivImage (ha : a ≠ 0) :
    (H¹ ⧸ LinearMap.range (a • (LinearMap.id : H¹ →ₗ[R] H¹))) ≃ₗ[R]
      LinearMap.range (continuousH1Reduction v hv a) := by
  rw [← continuousH1Reduction_ker v hv a ha]
  exact (continuousH1Reduction v hv a).quotKerEquivRange

#print axioms continuousH1Reduction_ker
#print axioms continuousH1ResidueEquivImage

end LiftingAudit
