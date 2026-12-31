module

public import GlobalProof.NormalizeValuation
public import GroundTheory.ProfiniteCohomology.LocalClassFormation.CupSymbolUnramified

@[expose] public section


/-! The degree with values in ℤ/m descends to the unramified extension
of degree m. Its value on arithmetic Frobenius is one. -/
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

abbrev level : IntermediateField F E := unramifiedLevel F E ⟨m,NeZero.pos m⟩
local notation "Lu" => level F E m

def degree (g : Gal(Lu/F)) : ZMod m := deg F E m (g.liftNormal E)

theorem degree_fix (g : Gal(E/F)) (hg : g ∈ (Lu).fixingSubgroup) :
    deg F E m g = 0 := by
  let n : ℕ+ := ⟨m,NeZero.pos m⟩
  have hζ := isPrimitiveRoot_unramifiedRoot F E n
  have hfix : g (unramifiedRoot F E n) = unramifiedRoot F E n :=
    hg ⟨_,mem_adjoin_simple_self F (unramifiedRoot F E n)⟩
  have hc : ((0 : ℕ) : ZMod n) = unramifiedCoord F g n :=
    (natCast_eq_unramifiedCoord_iff hζ g 0).2 (by rw [pow_zero,pow_one]; exact hfix)
  change ProfiniteInteger.proj n (unramifiedDegree F E g).toAdd = 0
  rw [proj_toAdd_unramifiedDegree,← hc,Nat.cast_zero]

theorem degree_res (g : Gal(E/F)) :
    degree F E m (AlgEquiv.restrictNormalHom Lu g) = deg F E m g := by
  let t := (AlgEquiv.restrictNormalHom Lu g).liftNormal E
  have h : g⁻¹ * t ∈ (Lu).fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv]
    change (AlgEquiv.restrictNormalHom Lu g)⁻¹ *
      ((AlgEquiv.restrictNormalHom Lu g).liftNormal E).restrictNormal Lu = 1
    rw [AlgEquiv.restrict_liftNormal,inv_mul_cancel]
  have hd := degree_fix F E m _ h
  change deg F E m t = _
  calc
    _ = deg F E m (g * (g⁻¹ * t)) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [deg_mul,hd,add_zero]

theorem degree_mul (g h : Gal(Lu/F)) :
    degree F E m (g*h) = degree F E m g + degree F E m h := by
  obtain ⟨x,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E:=E) g
  obtain ⟨y,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E:=E) h
  rw [← map_mul,degree_res,degree_res,degree_res,deg_mul]

theorem degree_frob [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
    [ValuativeExtension F E] :
    degree F E m (frob F Lu) = 1 := by
  obtain ⟨g,hg⟩ := unramifiedDegree_surjective (K:=F) (Ω:=E) (Multiplicative.ofAdd 1)
  have hf : AlgEquiv.restrictNormalHom Lu g = frob F Lu :=
    restrictNormalHom_unramifiedLevel_eq_frob hg ⟨m,NeZero.pos m⟩
  rw [← hf,degree_res]
  exact deg_frob F g hg

#print axioms degree_res
#print axioms degree_frob
end GlobalProof.FF.Brauer
end
