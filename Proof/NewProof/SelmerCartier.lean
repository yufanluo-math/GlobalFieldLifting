module

public import NewProof.SelmerPrimitive
public import NewProof.SelmerVector

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Perfect Cartier evaluation on finite quotients of a free lattice

The result applies to the actual trace-zero lattice even when the
residue characteristic divides the rank of the representation.
-/
noncomputable section
namespace NewProof.Selmer.Primitive
open LiftingAudit.SeedRootPowerLayers

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {π : R} {j m : ℕ} (C : Primitive π m)

def pairing (V : Type) [AddCommGroup V] [Module R V] (j : ℕ) :
    PowerLayer (V := V →ₗ[R] R) π j →+ (PowerLayer (V := V) π j →+ RationalCircle) :=
  AddMonoidHom.mk' (fun y => (C.lower j).comp ((evaluation π j).flip y).toAddMonoidHom)
    (by
      intro y z
      apply AddMonoidHom.ext
      intro x
      change C.lower j (evaluation π j x (y+z)) = C.lower j (evaluation π j x y) +
        C.lower j (evaluation π j x z)
      rw [map_add,map_add])

lemma balanced (r : R) (x : PowerLayer (V := V) π j) (y : PowerLayer (V := V →ₗ[R] R) π j) :
    C.pairing V j (r • y) x = C.pairing V j y (r • x) := by
  change C.lower j (evaluation π j x (r • y)) = C.lower j (evaluation π j (r • x) y)
  rw [map_smul (evaluation π j x),map_smul (evaluation π j),LinearMap.smul_apply]

variable [IsDomain R] [Finite I] [DecidableEq I]

lemma separation (b : Module.Basis I R V) (hπ : π ≠ 0) (h : j ≤ m) :
    Function.Injective (C.pairing V j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨f,rfl⟩ := layerProjection_surjective π j y
  apply (latticeEquiv b.dualBasis.equivFun π j).injective
  rw [lattice_mk,map_zero]
  funext i
  rw [Function.comp_apply,Module.Basis.equivFun_apply,Module.Basis.dualBasis_repr]
  change evaluation π j (layerProjection π j (b i)) (layerProjection π j f) = 0
  apply C.lower_primitive hπ h
  intro r
  rw [← LinearMap.smul_apply,← map_smul]
  exact DFunLike.congr_fun hy (r • layerProjection π j (b i))

lemma perfect [Finite (Coeff π j)] (b : Module.Basis I R V) (hπ : π ≠ 0) (h : j ≤ m) :
    Function.Bijective (C.pairing V j) := by
  let t := latticeEquiv b.equivFun π j
  let d := latticeEquiv b.dualBasis.equivFun π j
  let e := t.trans d.symm
  let : Finite (PowerLayer (V := V) π j) := Finite.of_injective t t.injective
  let A := (C.pairing V j).comp e.toLinearMap.toAddMonoidHom
  have ha := character_perfect A ((C.separation b hπ h).comp e.injective)
  refine ⟨C.separation b hπ h,fun χ => ?_⟩
  obtain ⟨x,hx⟩ := ha.2 χ
  exact ⟨e x,hx⟩

#print axioms perfect
#print axioms balanced
end NewProof.Selmer.Primitive
