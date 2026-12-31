module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

@[expose] public section


/-!
# Continuous cochains preserve exact discrete coefficient sequences

The source space X is an actual arbitrary topological space. Coefficient
modules carry actual discrete topologies. The induced maps on actual
ContinuousMap spaces are linear maps, and their injectivity, surjectivity,
and equality of image and kernel are proved rather than assumed.

No finiteness or compactness is needed: an arbitrary set section from a
discrete coefficient module is continuous. The section is not asserted
to be additive or linear.

For Galois cochains take X = G^n. Compatibility with the cochain
differentials requires equivariance of the coefficient maps and is not
modeled here; neither are the local lattice subcomplexes or global duality.
-/

namespace ContinuousCochainExactness

open CategoryTheory

set_option linter.unusedSectionVars false

universe u v w

variable {R : Type w} {X : Type v} {A B C : Type u} [Ring R] [TopologicalSpace X]
variable [AddCommGroup A] [Module R A] [TopologicalSpace A] [DiscreteTopology A]
variable [AddCommGroup B] [Module R B] [TopologicalSpace B] [DiscreteTopology B]
variable [AddCommGroup C] [Module R C] [TopologicalSpace C] [DiscreteTopology C]

local instance : IsTopologicalAddGroup A :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : IsTopologicalAddGroup B :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : IsTopologicalAddGroup C :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }

local instance : ContinuousConstSMul R A := ⟨fun _ => continuous_of_discreteTopology⟩
local instance : ContinuousConstSMul R B := ⟨fun _ => continuous_of_discreteTopology⟩
local instance : ContinuousConstSMul R C := ⟨fun _ => continuous_of_discreteTopology⟩

/-- Actual postcomposition on continuous cochains. -/
def postcompose (f : A →ₗ[R] B) : C(X, A) →ₗ[R] C(X, B) where
  toFun u := ⟨fun x => f (u x), continuous_of_discreteTopology.comp u.continuous⟩
  map_add' u v := by
    ext x
    exact f.map_add (u x) (v x)
  map_smul' r u := by
    ext x
    exact f.map_smul r (u x)

@[simp] theorem postcompose_apply (f : A →ₗ[R] B) (u : C(X, A)) (x : X) :
    postcompose f u x = f (u x) := rfl

/-- A genuine continuous set-theoretic right inverse to a surjection. -/
theorem continuous_section (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    ∃ s : C(C, B), ∀ c, g (s c) = c := by
  classical
  refine ⟨⟨fun c => Classical.choose (hg c), continuous_of_discreteTopology⟩, ?_⟩
  intro c
  exact Classical.choose_spec (hg c)

theorem postcompose_injective (f : A →ₗ[R] B) (hf : Function.Injective f) :
    Function.Injective (postcompose (X := X) f) := by
  intro u v huv
  ext x
  apply hf
  exact congrArg (fun w : C(X, B) => w x) huv

theorem postcompose_surjective (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    Function.Surjective (postcompose (X := X) g) := by
  obtain ⟨s, hs⟩ := continuous_section g hg
  intro u
  refine ⟨s.comp u, ?_⟩
  ext x
  exact hs (u x)

theorem postcompose_range_eq_kernel (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (postcompose (X := X) f) =
      LinearMap.ker (postcompose (X := X) g) := by
  classical
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    ext x
    change g (f (v x)) = 0
    have hmem : f (v x) ∈ LinearMap.ker g := by
      rw [← hexact]
      exact LinearMap.mem_range_self f (v x)
    exact hmem
  · intro hu
    have hpoint : ∀ x, g (u x) = 0 := by
      intro x
      exact congrArg (fun w : C(X, C) => w x) hu
    have hpre : ∀ b : LinearMap.ker g, ∃ a : A, f a = b.val := by
      intro b
      have hb : b.val ∈ LinearMap.range f := by
        rw [hexact]
        exact b.property
      exact hb
    let s : C(LinearMap.ker g, A) :=
      ⟨fun b => Classical.choose (hpre b), continuous_of_discreteTopology⟩
    let uk : C(X, LinearMap.ker g) :=
      ⟨fun x => ⟨u x, hpoint x⟩, u.continuous.subtype_mk _⟩
    refine ⟨s.comp uk, ?_⟩
    ext x
    exact Classical.choose_spec (hpre (uk x))

theorem postcompose_comp_zero (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hfg : g.comp f = 0) :
    (postcompose (X := X) g).comp (postcompose (X := X) f) = 0 := by
  ext u x
  exact congrArg (fun L : A →ₗ[R] C => L (u x)) hfg

/-- The actual induced short complex of continuous-cochain modules. -/
def continuousShortComplex (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hfg : g.comp f = 0) : ShortComplex (ModuleCat.{max u v} R) :=
  ShortComplex.moduleCatMk (R := R) (X₁ := C(X, A)) (X₂ := C(X, B)) (X₃ := C(X, C))
    (postcompose (X := X) f) (postcompose (X := X) g)
    (postcompose_comp_zero (X := X) f g hfg)

theorem continuousShortComplex_shortExact
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    (continuousShortComplex (X := X) f g hfg).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    exact postcompose_range_eq_kernel f g hexact
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact postcompose_injective f hf
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact postcompose_surjective g hg

#print axioms continuous_section
#print axioms postcompose_injective
#print axioms postcompose_surjective
#print axioms postcompose_range_eq_kernel
#print axioms continuousShortComplex_shortExact

end ContinuousCochainExactness
