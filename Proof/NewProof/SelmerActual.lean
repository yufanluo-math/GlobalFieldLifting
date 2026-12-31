module

public import NewProof.SelmerSystem

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Lemma 10.4 for the actual two Selmer conditions

The primal subgroup is cut out by restrictions into the images of
specified cocycle submodules. The dual is cut out by restrictions into
their orthogonal complements. No exactness on global cohomology or
pullback on local cohomology is assumed in this file.
-/

noncomputable section
namespace NewProof.Selmer

variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {π : R} {W : ℕ} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]

namespace Action

lemma killed_h1 (D : Action R G) (c : R) (kill : ∀ x : D.M, c • x = 0)
    (u : D.H1) : c • u = 0 := by
  obtain ⟨f,rfl⟩ := D.d.range.mkQ_surjective u
  have zero : c • f = 0 := Subtype.ext (funext fun g => kill (f.val g))
  rw [← map_smul,zero,map_zero]

end Action

namespace System
/-- The residue-field last-layer dimension with the induced action.
This construction uses only that the given coefficient is killed by
π^W. -/
def lastDimension [IsLocalRing R] (D : System G π W)
    (gen : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (kill : ∀ x : (D.coeff W).M, π ^ W • x = 0)
    (F : Submodule R (D.coeff W).H1) : ℕ :=
  let _ := residueAction π (W-1) F gen (fun u _ =>
    (D.coeff W).killed_h1 _ (by
      have := D.width
      rw [show W-1+1 = W by omega]
      exact kill) u)
  Module.finrank (IsLocalRing.ResidueField R) (layer π (W-1) F)

lemma lastDimension_eq [IsLocalRing R] (D : System G π W)
    (gen : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (kill : ∀ x : (D.coeff W).M, π ^ W • x = 0)
    (F : Submodule R (D.coeff W).H1) :
    D.lastDimension gen kill F = len R (layer π (W-1) F) := by
  have : Finite (D.coeff W).H1 := D.finiteH1 W
  exact dim_layer π (W-1) F gen (fun u _ =>
    (D.coeff W).killed_h1 _ (by
      have := D.width
      rw [show W-1+1 = W by omega]
      exact kill) u)

variable (D : System G π W) (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))

abbrev atPlace (i : ℕ) (v : V) := (D.coeff i).restrict (loc v) (hloc v)
abbrev incAt (i k : ℕ) (v : V) := (D.inc i k).localize (loc v) (hloc v)
abbrev redAt (k i : ℕ) (v : V) := (D.red k i).localize (loc v) (hloc v)

/-- These are hypotheses on cocycles, prior to taking cohomology. -/
structure LocalConditions where
  allowed : ∀ i v, Submodule R (D.atPlace loc hloc i v).cycles
  cobound : ∀ k v, (D.atPlace loc hloc k v).d.range ≤ allowed k v
  middle : ∀ i j k, 0 < i → 0 < j → i+j=k → k ≤ 2*W-1 → ∀ v,
    (allowed i v).map (D.incAt loc hloc i k v).z =
      allowed k v ⊓ (D.redAt loc hloc k j v).z.ker
  onto : ∀ i k, 0 < i → i < k → k ≤ 2*W-1 → ∀ v,
    (allowed k v).map (D.redAt loc hloc k i v).z = allowed i v

variable {D loc hloc}
namespace LocalConditions

variable (Z : D.LocalConditions loc hloc)
def image (i : ℕ) (v : V) : Submodule R (D.atPlace loc hloc i v).H1 :=
  (Z.allowed i v).map (D.atPlace loc hloc i v).cl

def primal (i : ℕ) : Submodule R (D.coeff i).H1 :=
  selmer (P := fun v => (D.atPlace loc hloc i v).H1) (fun v => (D.coeff i).res (loc v) (hloc v)) (Z.image i)

lemma local_pull (i k : ℕ) (hi : 0 < i) (ik : i < k) (hk : k ≤ 2*W-1) (v : V) :
    Z.image i v = (Z.image k v).comap (D.incAt loc hloc i k v).h1 := by
  have es := (D.seq i (k-i) k hi (by omega) (by omega) hk).localize (loc v) (hloc v)
  apply primal_comap (Z.allowed i v) (Z.allowed k v) (D.incAt loc hloc i k v).z
    (D.redAt loc hloc k (k-i) v).z (D.incAt loc hloc i k v).h1
    (D.atPlace loc hloc i v).cl (D.atPlace loc hloc k v).cl
    (Submodule.mkQ_surjective _) (Action.Hom.z_injective _ es.inj)
    (fun _ => rfl) es.zero_z (Z.middle i (k-i) k hi (by omega) (by omega) hk v)
  rw [Action.cl, Submodule.ker_mkQ]
  exact Z.cobound k v

lemma local_image (i k : ℕ) (hi : 0 < i) (ik : i < k) (hk : k ≤ 2*W-1) (v : V) :
    (Z.image k v).map (D.redAt loc hloc k i v).h1 = Z.image i v :=
  primal_image _ _ (D.redAt loc hloc k i v).z (D.redAt loc hloc k i v).h1
    (D.atPlace loc hloc i v).cl (D.atPlace loc hloc k v).cl
    (fun _ => rfl) (Z.onto i k hi ik hk v)

lemma primal_pull (i k : ℕ) (hi : 0 < i) (ik : i < k) (hk : k ≤ 2*W-1) :
    Z.primal i = (Z.primal k).comap (D.inc i k).h1 :=
  by
    ext x
    change (∀ v, (D.coeff i).res (loc v) (hloc v) x ∈ Z.image i v) ↔
      ∀ v, (D.coeff k).res (loc v) (hloc v) ((D.inc i k).h1 x) ∈ Z.image k v
    apply forall_congr'
    intro v
    rw [Z.local_pull i k hi ik hk, (D.inc i k).res_square]
    rfl

def primalTower : Tower π W := D.toTower Z.primal Z.primal_pull

variable (E : System G π W) {Q : Type} [AddCommGroup Q]
    (t : ∀ i v, Pairing R (D.atPlace loc hloc i v).H1 (E.atPlace loc hloc i v).H1 Q)

def dual (i : ℕ) : Submodule R (E.coeff i).H1 :=
  selmer (fun v => (E.coeff i).res (loc v) (hloc v))
    (fun v => perp (t i v) (Z.image i v))

variable (adj : ∀ i k, 0 < i → i < k → k ≤ 2*W-1 → ∀ v x y,
      (t k v).pair x ((E.incAt loc hloc i k v).h1 y) =
        (t i v).pair ((D.redAt loc hloc k i v).h1 x) y)
include adj

lemma dual_pull (i k : ℕ) (hi : 0 < i) (ik : i < k) (hk : k ≤ 2*W-1) :
    Z.dual E t i = (Z.dual E t k).comap (E.inc i k).h1 :=
  selmer_comap _ _ _ _ (E.inc i k).h1 (fun v => (E.incAt loc hloc i k v).h1)
    (fun v => (E.inc i k).res_square (loc v) (hloc v))
    (fun v => dual_comap (t i v) (t k v) (Z.image i v) (Z.image k v)
      (D.redAt loc hloc k i v).h1 (E.incAt loc hloc i k v).h1 (adj i k hi ik hk v)
      (Z.local_image i k hi ik hk v))

def dualTower : Tower π W := E.toTower (Z.dual E t) (Z.dual_pull E t adj)

/-- Both growth identities for the actual Selmer submodules. -/
theorem both_lengths :
    len R (layer π (W-1) (Z.primal W)) + len R (Z.primal (W-1)) = len R (Z.primal W) ∧
    len R (layer π (W-1) (Z.dual E t W)) + len R (Z.dual E t (W-1)) = len R (Z.dual E t W) :=
  ⟨Z.primalTower.growth D.width, (Z.dualTower E t adj).growth E.width⟩

/-- The dimension form of Lemma 10.4, for the primal Selmer group
itself and its orthogonal dual. -/
theorem lemma_10_4 [IsLocalRing R]
    (gen : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (kill : ∀ x : (D.coeff W).M, π ^ W • x = 0)
    (kill' : ∀ y : (E.coeff W).M, π ^ W • y = 0) :
    D.lastDimension gen kill (Z.primal W) = len R (Z.primal W) - len R (Z.primal (W-1)) ∧
    E.lastDimension gen kill' (Z.dual E t W) =
      len R (Z.dual E t W) - len R (Z.dual E t (W-1)) := by
  rw [D.lastDimension_eq, E.lastDimension_eq]
  obtain ⟨a,b⟩ := Z.both_lengths E t adj
  omega

end LocalConditions
end System

#print axioms System.LocalConditions.primalTower
#print axioms System.LocalConditions.dualTower
#print axioms System.LocalConditions.both_lengths
#print axioms System.LocalConditions.lemma_10_4
end NewProof.Selmer
