module

public import NewProof.SelmerQuotients

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Exactness on local conditions from their lattice models

There is a fixed lattice at each place. The datum at each length is an
embedding of its quotient in the local cocycles. Exactness is proved,
with no assumptions on the cohomology of these subgroups.
-/

noncomputable section
namespace NewProof.Selmer.System
open LiftingAudit.SeedRootPowerLayers

variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {π : R} {W : ℕ} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]

structure Lattices (D : System G π W) (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v)) where
  base : V → ModuleCat.{0} R
  embed : ∀ j v, PowerLayer (V := base v) π j →ₗ[R] (D.atPlace loc hloc j v).cycles
  injective : ∀ j, 0 < j → j ≤ 2*W-1 → ∀ v, Function.Injective (embed j v)
  cobound : ∀ j, 0 < j → j ≤ 2*W-1 → ∀ v,
    (D.atPlace loc hloc j v).d.range ≤ (embed j v).range
  include_eq : ∀ i k, 0 < i → ∀ ik : i < k, k ≤ 2*W-1 → ∀ v x,
    (D.incAt loc hloc i k v).z (embed i v x) = embed k v (incl π ik.le x)
  reduce_eq : ∀ j k, 0 < j → ∀ jk : j < k, k ≤ 2*W-1 → ∀ v x,
    (D.redAt loc hloc k j v).z (embed k v x) = embed j v (layerReduction π jk.le x)

namespace Lattices
variable {D : System G π W} {loc : ∀ v, L v →* G} {hloc : ∀ v, Continuous (loc v)}
    (A : D.Lattices loc hloc)

lemma middle (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (e : i+j=k) (hk : k ≤ 2*W-1) (v : V) :
    (A.embed i v).range.map (D.incAt loc hloc i k v).z =
      (A.embed k v).range ⊓ (D.redAt loc hloc k j v).z.ker := by
  have ik : i < k := by omega
  have jk : j < k := by omega
  ext f
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    rw [A.include_eq i k hi ik hk]
    refine ⟨⟨_,rfl⟩,?_⟩
    change (D.redAt loc hloc k j v).z (A.embed k v (incl π ik.le x)) = 0
    rw [A.reduce_eq j k hj jk hk,
      (quotient_exact π e (incl π ik.le x)).mpr ⟨x,rfl⟩, map_zero]
  · rintro ⟨⟨x,rfl⟩,hx⟩
    change (D.redAt loc hloc k j v).z (A.embed k v x) = 0 at hx
    rw [A.reduce_eq j k hj jk hk] at hx
    have hz := A.injective j hj (by omega) v (hx.trans (map_zero _).symm)
    obtain ⟨y,rfl⟩ := (quotient_exact π e x).mp hz
    exact ⟨_,⟨y,rfl⟩,A.include_eq i k hi ik hk v y⟩

lemma onto (j k : ℕ) (hj : 0 < j) (jk : j < k) (hk : k ≤ 2*W-1) (v : V) :
    (A.embed k v).range.map (D.redAt loc hloc k j v).z = (A.embed j v).range := by
  ext f
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(A.reduce_eq j k hj jk hk v x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := red_surjective π jk.le x
    exact ⟨_,⟨y,rfl⟩,A.reduce_eq j k hj jk hk v y⟩

def conditions : D.LocalConditions loc hloc where
  allowed j v := if 0 < j ∧ j ≤ 2*W-1 then (A.embed j v).range else ⊤
  cobound := by
    intro j v
    split
    · next h => exact A.cobound j h.1 h.2 v
    · exact le_top
  middle := by
    intro i j k hi hj eq hk v
    rw [if_pos (show 0 < i ∧ i ≤ 2*W-1 by omega),if_pos (show 0 < k ∧ k ≤ 2*W-1 by omega)]
    exact A.middle i j k hi hj eq hk v
  onto := by
    intro j k hj jk hk v
    rw [if_pos (show 0 < k ∧ k ≤ 2*W-1 by omega),if_pos (show 0 < j ∧ j ≤ 2*W-1 by omega)]
    exact A.onto j k hj jk hk v

lemma allowed (j : ℕ) (hj : 0 < j) (h : j ≤ 2*W-1) (v : V) :
    A.conditions.allowed j v = (A.embed j v).range :=
  if_pos ⟨hj,h⟩

#print axioms middle
#print axioms conditions
end Lattices
end NewProof.Selmer.System
