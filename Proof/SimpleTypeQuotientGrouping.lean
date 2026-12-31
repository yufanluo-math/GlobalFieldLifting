module

public import SimpleTypeIsotypicSpan
public import OriginalOrbitSummandDecomposition

@[expose] public section


noncomputable section
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 700000

namespace LiftingCharZero.CHT

variable {R A V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable (M : A → Submodule R V)

/-- Two entries of the actual simple family have the same constituent
type exactly when their acting-ring modules are isomorphic. -/
def constituentTypeSetoid : Setoid A where
  r a b := Nonempty (M a ≃ₗ[R] M b)
  iseqv := ⟨fun a => ⟨LinearEquiv.refl R (M a)⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

local notation "T" => Quotient (constituentTypeSetoid M)
local notation "cl" => fun a : A => @Quotient.mk _ (constituentTypeSetoid M) a

/-- Exactly the original simple summands in one constituent type. -/
def constituentTypeSummand (t : T) : Submodule R V :=
  ⨆ a : A, ⨆ (_ : (cl a) = t), M a

/-- The constituent-type summands recover the canonical Hom spans of
the original group algebra, with no choice of a representative in the
statement. They are independent and span the full residual space. -/
theorem constituentTypeSummands_internal [Fintype A]
    (hS : ∀ a, IsSimpleModule R (M a)) (hi : iSupIndep M) (ht : (⨆ a, M a) = ⊤) :
    (∀ a, constituentTypeSummand M (cl a) = simpleTypeHomSpan R V (M a)) ∧
    iSupIndep (constituentTypeSummand M) ∧ (⨆ t, constituentTypeSummand M t) = ⊤ := by
  classical
  have hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hInt
  let c (a : A) : V →ₗ[R] M a := (DirectSum.component R A (fun i => ↥(M i)) a).comp e.symm.toLinearMap
  have hz (a : A) (t : T) (hat : (cl a) ≠ t) : constituentTypeSummand M t ≤ LinearMap.ker (c a) := by
    unfold constituentTypeSummand
    refine iSup_le fun i => iSup_le fun hit x hx => ?_
    exact hInt.ofBijective_coeLinearMap_of_mem_ne (fun h : i = a => hat (h ▸ hit)) hx
  refine ⟨?_, ?_, ?_⟩
  · intro a
    let : IsSimpleModule R (M a) := hS a
    rw [simpleTypeHomSpan_eq_isotypic_summands M hS hi ht]
    unfold constituentTypeSummand
    congr 1
    funext b
    have h : ((cl b) = cl a) ↔ Nonempty (M a ≃ₗ[R] M b) := by
      constructor
      · intro h
        obtain ⟨e'⟩ : Nonempty (M b ≃ₗ[R] M a) := Quotient.exact h
        exact ⟨e'.symm⟩
      · rintro ⟨e'⟩
        exact Quotient.sound (show Nonempty (M b ≃ₗ[R] M a) from ⟨e'.symm⟩)
    rw [h]
  · apply iSupIndep_def.mpr
    intro t
    rw [disjoint_iff]
    refine le_antisymm (fun x hx => ?_) bot_le
    change x = 0
    apply e.symm.injective
    rw [map_zero]
    apply DFinsupp.ext
    intro a
    change c a x = 0
    by_cases ha : (cl a) = t
    · have hK : (⨆ (t') (_ : t' ≠ t), constituentTypeSummand M t') ≤ LinearMap.ker (c a) := by
        refine iSup_le fun t' => iSup_le fun hne => hz a t' ?_
        exact fun h => hne (h.symm.trans ha)
      exact hK hx.2
    · exact hz a t ha hx.1
  · apply le_antisymm le_top
    rw [← ht]
    apply iSup_le
    intro a
    exact (le_iSup₂ (f := fun i (_ : (cl i) = cl a) => M i) a rfl).trans
      (le_iSup (constituentTypeSummand M) (cl a))

/-- Every actual nonzero embedded simple module has the constituent
type of an original Maschke summand. Its type is obtained from a
nonzero coordinate projection of the given embedding. -/
theorem type_of_embedded_simple {W : Type*} [AddCommGroup W] [Module R W] [IsSimpleModule R W]
    (hS : ∀ a, IsSimpleModule R (M a)) (hi : iSupIndep M) (ht : (⨆ a, M a) = ⊤)
    (f : W →ₗ[R] V) (hf : f ≠ 0) : ∃ a, Nonempty (W ≃ₗ[R] M a) := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht)
  let c (a : A) : V →ₗ[R] M a := (DirectSum.component R A (fun i => ↥(M i)) a).comp e.symm.toLinearMap
  have he : ∃ a, (c a).comp f ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    ext x
    change f x = 0
    apply e.symm.injective
    rw [map_zero]
    apply DFinsupp.ext
    intro a
    exact DFunLike.congr_fun (h a) x
  obtain ⟨a, ha⟩ := he
  let : IsSimpleModule R (M a) := hS a
  exact ⟨a, ⟨LinearEquiv.ofBijective ((c a).comp f) (LinearMap.bijective_of_ne_zero ha)⟩⟩

#print axioms constituentTypeSummands_internal
#print axioms type_of_embedded_simple

end LiftingCharZero.CHT
