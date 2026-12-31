module

public import NewProof.SelmerIntegrated
public import NewProof.SelmerTameCondition

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Comparing the integral local conditions

A retained lattice is compared at the level of its integral matrix
cochains. At the new prime one uses only the two-coordinate calculation
of the tame family at parameter zero.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.Patch
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {a₀ : ℕ}
  {M : A.Patch G L}

namespace Realization
variable (F : M.Realization a₀)

abbrev Z (v : M.S) := (F.families.lattice v).Z
abbrev reader (v : M.S) := F.families.localReader (fun w => M.cont w) v
abbrev atPlace (v : M.S) := (M.P.T A.W).restrict (M.loc v) (M.cont v)
abbrev cl (v : M.S) (z : F.Z v) := (atPlace v).cl ((F.reader v).reduce z)

lemma cond_iff (v : M.S) (x : (atPlace v).H1) :
    x ∈ M.cond v ↔ ∃ z : F.Z v, F.cl v z = x := by
  have pos : 0 < A.W := by have := A.target.width; omega
  have le := Source.Families.fits A
  change x ∈ (M.data.Z.conditions.allowed A.W v).map (atPlace v).cl ↔ _
  erw [F.aligned,(F.families.lattices _ M.data.finiteT).allowed A.W pos le v]
  change x ∈ (F.families.embed (fun w => M.cont w) A.W v).range.map (atPlace v).cl ↔ _
  erw [F.families.embed_eq _ le v]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := SeedRootPowerLayers.layerProjection_surjective (V := F.Z v) π A.W z
    exact ⟨w,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨SeedRootPowerLayers.layerProjection π A.W z,rfl⟩,rfl⟩

lemma read_matrix (v : M.S) (z : F.Z v) (g : L v) :
    (matrixEquiv π A.W i (((F.reader v).reduce z).val g)).val =
      Local.modCochain π A.W z.val g := by
  change (matrixEquiv π A.W i (SeedRootPowerLayers.layerProjection π A.W
    (integralValue (F.families.lattice v) g z))).val = _
  rw [matrix_mk]
  rfl

end Realization

namespace Enlargement
variable [DecidableEq Place] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : A.Patch H L} {s : M.Selected} (U : Enlargement s N)
  (F : M.Realization a₀) (F' : N.Realization a₀)

lemma old_class (v : M.S) (z : F.Z v) (z' : F'.Z (U.old v))
    (same : z.val = z'.val) : U.traceMap v (F.cl v z) = F'.cl (U.old v) z' := by
  apply congrArg (Realization.atPlace (U.old v)).cl
  apply Subtype.ext
  funext g
  change ((F.reader v).reduce z).val g = ((F'.reader (U.old v)).reduce z').val g
  apply (matrixEquiv π A.W i).injective
  apply Subtype.ext
  erw [F.read_matrix,F'.read_matrix,same]
  rfl

lemma old_image (v : M.S) (same : F.Z v = F'.Z (U.old v)) :
    (M.cond v).map (U.traceMap v) = N.cond (U.old v) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := (F.cond_iff v x).mp hx
    have h : z.val ∈ F'.Z (U.old v) := same ▸ z.property
    exact (F'.cond_iff (U.old v) _).mpr ⟨⟨_,h⟩,(U.old_class F F' v z _ rfl).symm⟩
  · intro h
    obtain ⟨z,rfl⟩ := (F'.cond_iff (U.old v) y).mp h
    have hz : z.val ∈ F.Z v := same.symm ▸ z.property
    let w : F.Z v := ⟨_,hz⟩
    exact ⟨F.cl v w,(F.cond_iff v _).mpr ⟨w,rfl⟩,U.old_class F F' v w z rfl⟩

omit [IsTopologicalGroup G] in
lemma new_image (tame : TameInFrame π A.W i c s.frame (F'.Z U.new) U.φ U.τ) :
    (N.cond U.new).map U.tc =
      atTame (alpha π A.W i c s.frame) (rootLine π A.W A.target.distinct s.frame) := by
  ext p
  obtain ⟨x,y⟩ := p
  erw [← tame.criterion A.target.distinct x y]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨z,rfl⟩ := (F'.cond_iff U.new a).mp ha
    change (((F'.reader U.new).reduce z).val U.φ,((F'.reader U.new).reduce z).val U.τ) = (x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨z.val,z.property,(F'.read_matrix U.new z U.φ).symm,(F'.read_matrix U.new z U.τ).symm⟩
  · rintro ⟨z,hz,hx,hy⟩
    let a : F'.Z U.new := ⟨z,hz⟩
    refine ⟨F'.cl U.new a,(F'.cond_iff U.new _).mpr ⟨a,rfl⟩,?_⟩
    exact Prod.ext
      ((matrixEquiv π A.W i).injective (Subtype.ext ((F'.read_matrix U.new a U.φ).trans hx)))
      ((matrixEquiv π A.W i).injective (Subtype.ext ((F'.read_matrix U.new a U.τ).trans hy)))

#print axioms old_image
#print axioms new_image
end Enlargement
end NewProof.Selmer.Triples.Setup.Patch
