module

public import NewProof.SelmerEulerSequence
public import NewProof.SelmerCompactPT

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Locally constant representatives for the compact sequence

Relate the ordinary locally constant cocycles to the continuous-map
cochains of the compact cone, using exactly the same action.
-/
noncomputable section
namespace NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxRecDepth 7500
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 56000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (T : Action R G) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : G × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩


def cycleOne (x : C1 G T.M) (h : dOne R G T.M T.act ht x = 0) : T.cycles :=
  ⟨x,(IsLocallyConstant.iff_continuous _).mpr x.continuous,by
    intro g k
    have e := DFunLike.congr_fun h (g,k)
    change T.act g (x k) - x (g*k) + x g = 0 at e
    change x (g*k) = x g + T.act g (x k)
    apply sub_eq_zero.mp
    rw [← neg_zero,← e]
    abel⟩

def one (x : T.cycles) : C1 G T.M := ⟨x.val,x.property.1.continuous⟩

lemma one_closed (x : T.cycles) : dOne R G T.M T.act ht (one T x) = 0 := by
  ext ⟨g,h⟩
  change T.act g (x.val h) - x.val (g*h) + x.val g = 0
  rw [x.property.2]
  abel

def cycleTwo (x : C2 G T.M) (h : dTwo R G T.M T.act ht x = 0) : T.Z2 :=
  ⟨fun a b => x (a,b),(IsLocallyConstant.iff_continuous _).mpr x.continuous,by
    intro g k l
    have e := DFunLike.congr_fun h (g,k,l)
    change T.act g (x (k,l)) - x (g*k,l) + x (g,k*l) - x (g,k) = 0 at e
    change x (g,k) + x (g*k,l) = T.act g (x (k,l)) + x (g,k*l)
    apply sub_eq_zero.mp
    rw [← neg_zero,← e]
    abel⟩

def two (x : T.Z2) : C2 G T.M := ⟨Function.uncurry x.val,x.property.1.continuous⟩

lemma two_closed (x : T.Z2) : dTwo R G T.M T.act ht (two T x) = 0 := by
  ext ⟨g,h,k⟩
  change T.act g (x.val h k) - x.val (g*h) k + x.val g (h*k) - x.val g h = 0
  rw [show T.act g (x.val h k) - x.val (g*h) k + x.val g (h*k) - x.val g h =
    (T.act g (x.val h k) + x.val g (h*k)) - (x.val g h + x.val (g*h) k) by abel,
    x.property.2,sub_self]

abbrev cl₂ := T.d1.range.mkQ

theorem cl₂_zero (x : T.Z2) :
    cl₂ T x = 0 ↔ ∃ b : C1 G T.M, dOne R G T.M T.act ht b = two T x := by
  change (Submodule.Quotient.mk x : T.H2) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨b.val,(show IsLocallyConstant b.val from b.property).continuous⟩,rfl⟩
  · rintro ⟨b,h⟩
    exact ⟨⟨b,(IsLocallyConstant.iff_continuous _).mpr b.continuous⟩,
      Subtype.ext (funext fun g => funext fun k => DFunLike.congr_fun h (g,k))⟩

#print axioms cl₂_zero
end NewProof.Selmer.Standard.Compact
