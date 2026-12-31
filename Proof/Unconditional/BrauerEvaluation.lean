module

public import Unconditional.BrauerFactor

@[expose] public section


/-! The boundary of a rational primitive represents the character
given by its reduction modulo integers. Consequently the invariant
is its value on arithmetic Frobenius, with the indicated sign. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open GroundTheory.GroupCoh
section Eval
open GroundTheory.LocalField ValuativeRel
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsUnramified K L]

theorem finite_eval (c : groupCohomology.cocycles₂ (galUnitsZ K L))
    (d : Gal(L/K) → ℚ)
    (hd : ∀ g h : Gal(L/K), ((unitsValuation K L).hom (c (g,h)) : ℚ) =
      d g + d h - d (g*h)) :
    QZ.toAddCircle (unramifiedInv K L ((groupCohomology.H2π _).hom c)) =
      (d (frob K L) : RationalCircle) := by
  let χ : Additive Gal(L/K) →+ RationalCircle :=
    AddMonoidHom.mk' (fun g => (d g.toMul : RationalCircle)) (by
      intro g h
      change (d (g.toMul*h.toMul) : RationalCircle) = (d g.toMul : RationalCircle) + _
      rw [eq_comm,← sub_eq_zero,← AddCircle.coe_add,← AddCircle.coe_sub,← hd]
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨_,zsmul_one _⟩)
  obtain ⟨hx,hcl⟩ := h2IntAddEquiv_symm_apply_eq_H2_class Gal(L/K) χ d (fun _ => rfl)
    (fun a => (unitsValuation K L).hom (c a)) hd
  have hval : (h2Valuation K L).hom ((groupCohomology.H2π _).hom c) =
      (h2IntAddEquiv Gal(L/K)).symm χ := by
    rw [hcl,h2Valuation]
    erw [groupCohomology.H2π_comp_map_apply]
    rfl
  rw [unramifiedInv_apply,hval,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  rfl

end Eval
open GroundTheory.LocalField GroundTheory.LocalField.Abstract IntermediateField ValuativeRel
variable (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E] (m : ℕ) [NeZero m]
local notation "Lu" => level F E m
local notation "Hu" => Gal(Lu/F)
local notation "Zu" => galUnitsZ F Lu
variable (z : ZMod m → ZMod m → Eˣ) (hf : ∀ i j, ∀ g : Gal(E/F), g • z i j = z i j)
  (hz : (fun g h => z (deg F E m g) (deg F E m h)) ∈ brauerCycles F E)


theorem valuation_entry [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
    [ValuativeExtension F E] (i j : ZMod m) :
    (unitsValuation F Lu).hom (entry F E m z hf i j : Zu) = order F (z i j) := by
  change ord (algebraMap F Lu (fromFixed F (z i j))) = ord (fromFixed F (z i j))
  rw [ord_algebraMap,IsUnramified.ramificationIndex_eq_one (K:=F) (L:=Lu),Nat.cast_one,one_mul]

include hz hf in
theorem evaluation [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
    [ValuativeExtension F E]
    (d : ZMod m → ℚ) (hd : ∀ i j, (order F (z i j) : ℚ) = d i + d j - d (i+j)) :
    QZ.toAddCircle (unramifiedInv F Lu
      ((groupCohomology.H2π _).hom (finiteCycle F E m z hf hz))) = (d 1 : RationalCircle) := by
  have h (g h : Hu) :
      ((unitsValuation F Lu).hom (finiteCycle F E m z hf hz (g,h)) : ℚ) =
        (d ∘ degree F E m) g + (d ∘ degree F E m) h - (d ∘ degree F E m) (g*h) := by
    change ((unitsValuation F Lu).hom (entry F E m z hf (degree F E m g)
      (degree F E m h) : Zu) : ℚ) = _
    rw [valuation_entry,hd,Function.comp_apply,Function.comp_apply,Function.comp_apply,degree_mul]
  rw [finite_eval F Lu (finiteCycle F E m z hf hz) (d ∘ degree F E m) h,
    Function.comp_apply,degree_frob]

#print axioms finite_eval
#print axioms evaluation
end GlobalProof.FF.Brauer
end
