module

public import Unconditional.TsenQuotient
public import Unconditional.BrauerKernelH90

@[expose] public section


/-! Over a function field with algebraically closed constants,
each cyclic factor set is a coboundary. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField Module NewProof.Temporary.PT NewProof.Moving.Number
set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] {m : ℕ} [NeZero m]
local notation "G" => Gal(E/F)
local notation "Q" => Multiplicative (ZMod m)

theorem period_norm (ν : G →* Q) (t : G) (ht : ν t = Multiplicative.ofAdd 1)
    (y : fixedField ν.ker) :
    (∏ i ∈ Finset.range m, (t^i) (y.val)) =
      algebraMap F E (Algebra.norm F y) := by
  let L := fixedField ν.ker
  let r : G →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hk : r.ker = ν.ker := by
    rw [show r = _ from (rfl : r = AlgEquiv.restrictNormalHom L),restrictNormalHom_ker]
    exact fixingSubgroup_fixedField _
  have iff' (a b : G) : r a = r b ↔ ν a = ν b := by
    rw [← div_eq_one,← map_div,← MonoidHom.mem_ker,hk,MonoidHom.mem_ker,map_div,div_eq_one]
  have ht' (i : ℕ) : (ν (t^i)).toAdd = (i : ZMod m) := by
    rw [map_pow ν,ht,← ofAdd_nsmul,nsmul_eq_mul,mul_one]
    rfl
  have eq (i : ℕ) (hi : i < m) : (ν (t^i)).toAdd.val = i := by
    rw [ht',ZMod.val_natCast_of_lt hi]
  rw [IsScalarTower.algebraMap_apply F L E,Algebra.norm_eq_prod_automorphisms,
    map_prod]
  refine Finset.prod_bij (fun i _ => r (t^i)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    have hu := congrArg (fun u : Q => u.toAdd.val) ((iff' _ _).mp he)
    simpa only [eq i (Finset.mem_range.mp hi),eq j (Finset.mem_range.mp hj)] using hu
  · intro g _
    obtain ⟨s,rfl⟩ := (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=L) E) g
    refine ⟨(ν s).toAdd.val,Finset.mem_range.mpr (ZMod.val_lt _),(iff' _ _).mpr ?_⟩
    apply Multiplicative.toAdd.injective
    rw [ht',ZMod.natCast_zmod_val]
  · intro i _
    exact (AlgEquiv.restrictNormalHom_apply L (t^i) y).symm

theorem split_period (C : Type) [Field C] [IsAlgClosed C] [Algebra C F] [IsFunctionField C F]
    (ν : G →* Q) (onto : Function.Surjective ν) (x : Fˣ) :
    ∃ b : G → Eˣ, ∀ g h : G, (Units.map (algebraMap F E) x : Eˣ) ^
      carry (ν g).toAdd (ν h).toAdd = factor b g h := by
  obtain ⟨t,ht⟩ := onto (Multiplicative.ofAdd 1)
  obtain ⟨y,hy⟩ := norm C (fixedField ν.ker) x.val
  have hne : y ≠ 0 := by
    intro h
    apply x.ne_zero
    rw [← hy,h,Algebra.norm_zero]
  let u := Units.mk0 y.val (show y.val ≠ 0 from (map_ne_zero (fixedField ν.ker).val).mpr hne)
  have eq : partialNorm t u m = Units.map (algebraMap F E) x := by
    apply Units.ext
    rw [partialNorm,Units.coe_prod]
    change (∏ i ∈ Finset.range m, (t^i) y.val) = algebraMap F E x.val
    rw [period_norm ν t ht y,hy]
  rw [← eq]
  exact carry_split ν t ht u (fun g hg => Units.ext ((mem_fixedField_iff _ _).mp y.property g hg))

#print axioms split_period
end GlobalProof.FF.Tsen
end
