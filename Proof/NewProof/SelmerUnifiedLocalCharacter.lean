module

public import NewProof.SelmerUnifiedLocalScalar
public import NewProof.SelmerUnifiedDigits
public import NewProof.SelmerCompactExact

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The induced invariant on ℤ/m(1)

The scalar invariant is the unique character whose value divided
by m is the ordinary local Brauer invariant.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open NewProof.Moving.Number NewProof.Temporary.PT
variable {H : Type} [Group H] [TopologicalSpace H] {v : Place K}
  {m : ℕ} [NeZero m] {ω : H →* (ZMod m)ˣ}

namespace LocalRoot
variable (a : LocalRoot v ω)

def cochainClass : scalarCycles ω →+ BrauerAt v := AddMonoidHom.mk'
    (fun c => brauerRead v (a.toUnits c)) (by
  intro x y
  rw [brauerRead_cycle v _ (a.closed _),brauerRead_cycle v _ (a.closed x),
    brauerRead_cycle v _ (a.closed y)]
  have e : (⟨a.toUnits (x+y),a.closed _⟩ : brauerCycles v) =
      ⟨a.toUnits x,a.closed x⟩ * ⟨a.toUnits y,a.closed y⟩ := by
    apply Subtype.ext
    funext g h
    change (roots a.primitive (x.val _ _ + y.val _ _)).toMul = _
    rw [map_add]
    rfl
  rw [e,map_mul]
  rfl)

lemma descends : ∃ f : scalarH2 ω →+ BrauerAt v,
    ∀ c, f ((scalarBoundaries ω).mkQ c) = brauerRead v (a.toUnits c) := by
  obtain ⟨f,hf⟩ := Compact.through_quotient (A := BrauerAt v) (Y := scalarH2 ω) (scalarBoundaries ω).mkQ.toAddMonoidHom
    (Submodule.mkQ_surjective _) a.cochainClass
    (fun c h => (a.zero_iff c).mpr ((Submodule.Quotient.mk_eq_zero _).mp h))
  exact ⟨f,hf⟩

def classMap : scalarH2 ω →+ BrauerAt v := a.descends.choose

lemma classMap_apply (c : scalarCycles ω) :
    a.classMap ((scalarBoundaries ω).mkQ c) = brauerRead v (a.toUnits c) :=
  a.descends.choose_spec c

theorem classMap_injective : Function.Injective a.classMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨c,rfl⟩ := Submodule.mkQ_surjective (scalarBoundaries ω) x
  rw [classMap_apply]
  intro hc
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((a.zero_iff c).mp hc)

def invariant (ν : BrauerInvariant K) : scalarH2 ω →ₗ[ZMod m] ZMod m :=
  readCharacter m ((ν v).comp a.classMap)

lemma invariant_apply (ν : BrauerInvariant K) (c : scalarCycles ω) :
    embed m (a.invariant ν ((scalarBoundaries ω).mkQ c)) =
      ν v (brauerRead v (a.toUnits c)) := by
  rw [← classMap_apply]
  exact readCharacter_apply ((ν v).comp a.classMap) _

theorem invariant_injective {ν : BrauerInvariant K} (h : Function.Injective (ν v)) :
    Function.Injective (a.invariant ν) := by
  intro x y e
  apply a.classMap_injective
  apply h
  exact (readCharacter_apply ((ν v).comp a.classMap) x).symm.trans
    ((congrArg (embed m) e).trans (readCharacter_apply ((ν v).comp a.classMap) y))

#print axioms invariant_apply
#print axioms invariant_injective
end LocalRoot
end NewProof.Selmer.Unified
