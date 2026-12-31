module

public import Unconditional.TsenSplit
public import Unconditional.BrauerGeoInput

@[expose] public section


/-! Base change to an algebraic closure of the constants. Finite
generation is checked as a field extension, including in the inseparable case. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField Module
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 100000

variable (k K : Type) [Field k] [Field K] [Algebra k K]
local notation "Ω" => AlgebraicClosure K
local notation "C" => algebraicClosure k Ω
local notation "B" => IntermediateField.adjoin K (C : Set Ω)

def constants : C →+* B :=
  (algebraMap C Ω).codRestrict B (fun x => subset_adjoin K _ x.property)

theorem generated [IsFunctionField k K] :
    letI : Algebra C B := (constants k K).toAlgebra
    Algebra.EssFiniteType C B := by
  letI : Algebra C B := (constants k K).toAlgebra
  have := essFiniteType (k:=k) (K:=K)
  obtain ⟨s,hs,hs'⟩ := fg_def.mp (fg_top k K)
  let T := IntermediateField.adjoin C (algebraMap K B '' s)
  have hK (x : K) : algebraMap K B x ∈ T := by
    have hx : x ∈ IntermediateField.adjoin k s := by rw [hs']; exact mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact subset_adjoin C _ ⟨x,hx,rfl⟩
    | algebraMap x =>
      have he : algebraMap K B (algebraMap k K x) = algebraMap C B (algebraMap k C x) := by
        apply Subtype.ext
        exact (IsScalarTower.algebraMap_apply k K Ω x).symm
      rw [he]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact T.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact T.inv_mem hx
  have eq : T = ⊤ := by
    apply top_unique
    rintro ⟨x,hx⟩ hh
    clear hh
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact T.algebraMap_mem (⟨x,hx⟩ : C)
    | algebraMap x => exact hK x
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
    | inv x _ hx => exact T.inv_mem hx
  exact fg_top_iff.mp (fg_def.mpr ⟨_,hs.image _,eq⟩)

theorem separable [Finite k] : Algebra.IsSeparable K B := by
  rw [IntermediateField.isSeparable_adjoin_iff_isSeparable K Ω]
  intro x hx
  let y : C := ⟨x,hx⟩
  have he := Algebra.IsSeparable.isSeparable k y
  exact (he.map (C).val (C).val.injective).tower_top K

theorem generic_base [IsFunctionField k K] (D L : Type) [Field D] [Field L]
    [Algebra k D] [Algebra.IsAlgebraic k D] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Algebra.IsAlgebraic K L]
    [Algebra D L] [IsScalarTower k D L] [Algebra.EssFiniteType D L] :
    IsFunctionField D L := by
  obtain ⟨x,hx,-⟩ := IsFunctionField.exists_transcendental_finiteDimensional (k:=k) (K:=K)
  have hx' : Transcendental k (algebraMap K L x) :=
    (transcendental_algebraMap_iff (algebraMap K L).injective).mpr hx
  have ht := hx'.extendScalars D
  have h := trdeg_add_eq (A:=L) k K
  rw [trdeg_eq_one (k:=k) (K:=K),trdeg_eq_zero,add_zero] at h
  have e := trdeg_add_eq (A:=L) k D
  rw [trdeg_eq_zero,zero_add,← h] at e
  have hb : IsTranscendenceBasis D ((↑) : ({algebraMap K L x} : Set L) → L) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff (⟨_, rfl⟩ : ({algebraMap K L x} : Set L))).2 ht)
      (by rw [e, Cardinal.mk_singleton])
  have halg := hb.isAlgebraic_field
  rw [Subtype.range_coe] at halg
  have : Algebra.EssFiniteType (IntermediateField.adjoin D {algebraMap K L x}) L :=
    Algebra.EssFiniteType.of_comp D _ L
  exact ⟨_,ht,Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

theorem base_field [Finite k] [IsFunctionField k K] :
    letI : Algebra C B := (constants k K).toAlgebra
    IsFunctionField C B := by
  letI : Algebra C B := (constants k K).toAlgebra
  letI : Algebra k B := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k C B := IsScalarTower.of_algebraMap_eq (fun x => by
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply k K Ω x).symm)
  haveI : Algebra.IsSeparable K B := separable k K
  haveI : Algebra.EssFiniteType C B := generated k K
  exact generic_base k K C B

#print axioms base_field
end GlobalProof.FF.Tsen
end
