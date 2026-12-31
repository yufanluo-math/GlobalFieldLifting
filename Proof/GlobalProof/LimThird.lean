module

public import NewProof.SelmerCompactThird
public import NewProof.TemporaryInflation

@[expose] public section


/-!
# Comparing two conventions for compactly supported cohomology

In Lim's shifted cone the differential is (d x, -res x - d y).
The number field project changes the sign on local coordinates of
degree three only. We identify the actual cycle spaces, the images
of differentials and the quotient groups.
-/
noncomputable section
namespace GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 11000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (T : Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩

local notation "K₂" => CompactTwo Q T.M V L
local notation "K₃" => CompactThree Q T.M V L
local notation "Z₃" => compactZ3 loc hc T ht
local notation "δ₃" => boundary3 loc hc T ht
local notation "d₂" => dTwo R Q T.M T.act ht
local notation "res₂" => restrictTwo R Q T.M V L loc hc
local notation "d₁[" i "]" => dOne R (L i) T.M (localAction R Q T.M V L loc T.act i)
  (continuous_localAction R Q T.M V L loc hc T.act ht i)
local notation "d₂[" i "]" => dTwo R (L i) T.M (localAction R Q T.M V L loc T.act i)
  (continuous_localAction R Q T.M V L loc hc T.act ht i)

def signThree (V : Type) (L : V → Type) [∀ i, TopologicalSpace (L i)] :
    (K₃) →ₗ[R] (K₃) where
  toFun z := (z.1,-z.2)
  map_add' _ _ := Prod.ext rfl (neg_add _ _)
  map_smul' r z := Prod.ext rfl (smul_neg r z.2).symm

local notation "σ" => signThree T V L

omit [IsTopologicalGroup Q] [∀ i, IsTopologicalGroup (L i)] [∀ i, Group (L i)] in
theorem signThree_twice (x : K₃) : σ (σ x) = x := Prod.ext rfl (neg_neg x.2)

def cycles : Submodule R (K₃) := (Z₃).comap σ

theorem cycles_iff (z : K₃) :
    z ∈ cycles loc hc T ht ↔
    closed3 T z.1 ∧ ∀ i, d₂[i] (z.2 i) = -resThree loc hc T i z.1 := by
  change (closed3 T z.1 ∧ ∀ i, d₂[i] (-(z.2 i)) = resThree loc hc T i z.1) ↔ _
  simp only [map_neg,neg_eq_iff_eq_neg]

def onCycles : (Z₃) ≃ₗ[R] cycles loc hc T ht where
  toFun z := ⟨σ z.val, show σ (σ z.val) ∈ Z₃ from (signThree_twice T z.val).symm ▸ z.property⟩
  invFun z := ⟨σ z.val,z.property⟩
  left_inv z := Subtype.ext (signThree_twice T z.val)
  right_inv z := Subtype.ext (signThree_twice T z.val)
  map_add' z z' := Subtype.ext (map_add σ z.val z'.val)
  map_smul' t z := Subtype.ext (map_smul σ t z.val)

def delta : (K₂) →ₗ[R] cycles loc hc T ht :=
  (onCycles loc hc T ht).toLinearMap.comp (δ₃)

theorem delta_formula (z : K₂) :
    (delta loc hc T ht z).val =
      (d₂ z.1,fun i => -(res₂ i z.1) - d₁[i] (z.2 i)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change -(res₂ i z.1 + d₁[i] (z.2 i)) = _
  exact (neg_add _ _).trans (sub_eq_add_neg _ _).symm

abbrev H3 := cycles loc hc T ht ⧸ (delta loc hc T ht).range

def compare : compactH3 loc hc T ht ≃ₗ[R] H3 loc hc T ht :=
  Temporary.PT.ByInertia.quotientEquiv (δ₃).range (delta loc hc T ht).range
    (onCycles loc hc T ht).toLinearMap (onCycles loc hc T ht).surjective (by
      intro x
      change (onCycles loc hc T ht) x ∈ _ ↔ Submodule.Quotient.mk x = 0
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨a,h⟩
        exact ⟨a,(onCycles loc hc T ht).injective h⟩
      · rintro ⟨a,rfl⟩
        exact ⟨a,rfl⟩)

#print axioms cycles_iff
#print axioms delta_formula
#print axioms compare
end GlobalProof.FF.Lim
end
