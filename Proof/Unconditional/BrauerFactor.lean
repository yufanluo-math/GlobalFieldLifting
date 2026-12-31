module

public import Unconditional.BrauerDegree
public import Unconditional.BrauerEmbedding

@[expose] public section


/-! Descent of a fixed-valued factor set to the finite unramified level.
Inflation recovers the original class, including its precise normalization. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open GroundTheory.LocalField GroundTheory.LocalField.Abstract IntermediateField ValuativeRel
variable (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E] (m : ℕ) [NeZero m]
local notation "Lu" => level F E m
local notation "Hu" => Gal(Lu/F)
local notation "Zu" => galUnitsZ F Lu
variable (z : ZMod m → ZMod m → Eˣ) (hf : ∀ i j, ∀ g : Gal(E/F), g • z i j = z i j)
  (hz : (fun g h => z (deg F E m g) (deg F E m h)) ∈ brauerCycles F E)

def entry (i j : ZMod m) : (Zu).ρ.invariants :=
  unitsInvariant F Lu (Units.mk0 (fromFixed F (z i j)) (fromFixed_ne F _ (hf i j)))

theorem entry_res (i j : ZMod m) :
    (unitsRestrictHom Lu).hom (entry F E m z hf i j : Additive (Lu)ˣ) =
      Additive.ofMul (z i j) := by
  apply Additive.toMul.injective
  apply Units.ext
  exact fromFixed_image F (z i j) (hf i j)

theorem restrict_inj : Function.Injective (unitsRestrictHom Lu).hom := by
  intro x y h
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap Lu E).injective
  exact congrArg (fun t : Additive Eˣ => (t.toMul : E)) h

def finiteCycle (hf : ∀ i j, ∀ g : Gal(E/F), g • z i j = z i j)
    (hz : (fun g h => z (deg F E m g) (deg F E m h)) ∈ brauerCycles F E) :
    groupCohomology.cocycles₂ Zu := by
  let w (g h : Hu) := entry F E m z hf (degree F E m g) (degree F E m h)
  refine ⟨fun p => (w p.1 p.2 : Zu),?_⟩
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h k
  rw [(w h k).property g]
  apply restrict_inj F E m
  rw [map_add,map_add]
  unfold w
  rw [entry_res,entry_res,entry_res,entry_res]
  obtain ⟨x,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E:=E) g
  obtain ⟨y,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E:=E) h
  obtain ⟨u,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E:=E) k
  simp only [← map_mul,degree_res]
  have he := hz.2 x y u
  change z (deg F E m x) (deg F E m y) * z (deg F E m (x*y)) (deg F E m u) =
    (x • z (deg F E m y) (deg F E m u)) * z (deg F E m x) (deg F E m (y*u)) at he
  rw [hf,mul_comm] at he
  exact congrArg Additive.ofMul he

include hz hf in
theorem lifted :
    into F E (brauerRead F E (fun g h => z (deg F E m g) (deg F E m h))) =
    cohomologyULiftIntAddEquiv (galUnits.{0} F E) 2
      ((brauerInflation Lu).hom ((groupCohomology.H2π _).hom
        ((cocycles₂IntRepAddEquiv (galUnitsHom F Lu)).symm (finiteCycle F E m z hf hz)))) := by
  let c := (cocycles₂IntRepAddEquiv (galUnitsHom F Lu)).symm (finiteCycle F E m z hf hz)
  obtain ⟨w,hw,hc⟩ := exists_cocycle_brauerInflation Lu c
  rw [hw]
  apply into_read_ulift F E _ hz w
  intro v
  rw [hc]
  change (unitsRestrictHom Lu).hom (entry F E m z hf
    (degree F E m (AlgEquiv.restrictNormalHom Lu (v 0)))
    (degree F E m (AlgEquiv.restrictNormalHom Lu (v 1))) : Additive (Lu)ˣ) = _
  rw [entry_res,degree_res,degree_res]

#print axioms lifted
end GlobalProof.FF.Brauer
end
