module

public import GlobalProof.CheboNormal
public import GlobalProof.Prolong
public import GlobalProof.CGPlaceBasic
public import GroundTheory.ProfiniteCohomology.RestrictedRamification.LocalMaps

@[expose] public section


/-!
# Inertia and restriction through finite extensions

The restricted-ramification quotient kills inertia for every choice of
prolongation. This remains true after restriction to the Galois group
of an algebraic extension away from the primes above the original set.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.ProfCoh GroundTheory.FunctionField IsLocalRing
open scoped Pointwise
set_option maxRecDepth 13000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {K M : Type} [Field K] [Field M]
local notation "Ω" => AlgebraicClosure K
local notation "Y" => GlobalProof.FF.places K

theorem kill_any (S : Finset (FinPrime K)) (a : Point K) (h : a.v ∉ S)
    (g : D a) (hg : g ∈ I a) : (Y).proj S g.val = 1 := by
  obtain ⟨u,hu⟩ := transitive K (base a.v) a rfl
  obtain ⟨z,rfl⟩ := conj_surj hu g
  have hz := (conj_inertia hu z).mp hg
  have he : (Y).proj S z.val = 1 := (Y).kill S a.v h z hz
  change (Y).proj S (u*z.val*u⁻¹) = 1
  rw [map_mul,map_mul,map_inv,he,mul_one,mul_inv_cancel]

theorem inertia_criterion {a : Point K} (g : D a) :
    g ∈ I a ↔ ∀ x ∈ a.w, g.val x - x ∈ a.w.nonunits := by
  change MulSemiringAction.toRingAut (D a) (ResidueField a.w) g = 1 ↔ _
  have criterion (x : a.w) :
      g • residue a.w x = residue a.w x ↔ g.val x.val - x.val ∈ a.w.nonunits := by
    rw [← ResidueField.residue_smul,← sub_eq_zero,← map_sub,residue_eq_zero_iff]
    exact (ValuationSubring.coe_mem_nonunits_iff (a:=g • x - x)).symm
  constructor
  · intro h x hx
    exact (criterion ⟨x,hx⟩).mp (DFunLike.congr_fun h _)
  · intro h
    ext r
    obtain ⟨x,rfl⟩ := residue_surjective r
    exact (criterion x).mpr (h _ x.property)

theorem stable_iff {a : Point K} (g : D a) (x : Ω) :
    g.val x ∈ a.w ↔ x ∈ a.w := by
  have h : g.val • a.w = a.w := g.property
  calc
    _ ↔ g.val x ∈ g.val • a.w := by rw [h]
    _ ↔ _ := by
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change g.val.symm (g.val x) ∈ a.w ↔ _
      rw [g.val.symm_apply_apply]

variable [Algebra K M] [Algebra.IsAlgebraic K M]

def below (K : Type) [Field K] [Algebra K M] [Algebra.IsAlgebraic K M]
    (v : FinPrime M) : FinPrime K :=
  ⟨v.val.comap (algebraMap K M),by
    intro h
    let w : Place K M := ⟨v.val,v.property,fun c => by
      change c ∈ v.val.comap (algebraMap K M)
      rw [h]
      trivial⟩
    exact v.property (top_unique (fun x _ =>
      w.mem_ring_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)))⟩

def belowPoint (B : Ω →ₐ[K] AlgebraicClosure M) (a : Point M) : Point K where
  v := below K a.v
  w := a.w.comap B.toRingHom
  liesOver := by
    ext x
    change B (algebraMap K Ω x) ∈ a.w ↔ algebraMap K M x ∈ a.v.val
    rw [B.commutes,IsScalarTower.algebraMap_apply K M (AlgebraicClosure M),
      ← ValuationSubring.mem_comap,a.liesOver]

theorem kill_transfer (S : Finset (FinPrime K)) (B : Ω →ₐ[K] AlgebraicClosure M)
    (a : Point M) (h : below K a.v ∉ S)
    (g : D a) (hg : g ∈ I a) : (Y).proj S (decompHom M B g.val) = 1 := by
  let b := belowPoint B a
  have he : decompHom M B g.val ∈ D b := by
    apply Chebo.stabilizes
    intro x
    change B (decompHom M B g.val x) ∈ a.w ↔ B x ∈ a.w
    rw [decompHom_apply]
    exact stable_iff g _
  let d : D b := ⟨_,he⟩
  apply kill_any S b h d
  rw [inertia_criterion]
  intro x hx
  change decompHom M B g.val x - x ∈ (a.w.comap B.toRingHom).nonunits
  rw [Prolong.small_comap]
  change B (decompHom M B g.val x - x) ∈ a.w.nonunits
  rw [map_sub,decompHom_apply]
  exact (inertia_criterion g).mp hg _ hx

#print axioms kill_transfer
end GlobalProof.FF.EulerGrowth
end
