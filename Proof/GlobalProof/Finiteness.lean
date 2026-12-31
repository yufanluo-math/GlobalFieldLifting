module

public import GlobalProof.CGPlaces
public import GlobalProof.CompactGalois

@[expose] public section


/-!
# Finitely many ramified primes

For a point of the algebraic closure, discard the poles of the point and of
the inverses of all nonzero differences with conjugates. Inertia must then
fix the point. Apply this to a finite basis of a field cutting out a given
open subgroup of the absolute Galois group.
-/
noncomputable section
namespace GlobalProof
open IsLocalRing
open scoped Topology
variable {K : Type} [Field K]

def polesAbove (x : AlgebraicClosure K) : Set (FinPrime K) :=
  { v | ∃ w : ValuationSubring (AlgebraicClosure K),
    w.comap (algebraMap K (AlgebraicClosure K)) = v.val ∧ x ∉ w }

def movedByInertia (x : AlgebraicClosure K) : Set (FinPrime K) :=
  { v | ∃ w : ValuationSubring (AlgebraicClosure K),
    w.comap (algebraMap K (AlgebraicClosure K)) = v.val ∧
      ∃ g : w.decompositionSubgroup K, g ∈ w.inertiaSubgroup K ∧ g.val x ≠ x }

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
include F

omit [Finite F] in
private theorem functionField_tower (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D]
    [Algebra (RatFunc F) D] [IsScalarTower (RatFunc F) K D] : FunctionField F D :=
  Module.Finite.trans K D

theorem finite_polesAbove (x : AlgebraicClosure K) :
    (polesAbove x).Finite := by
  let D := IntermediateField.adjoin K {x}
  let y : D := ⟨x,IntermediateField.mem_adjoin_simple_self K x⟩
  let : FiniteDimensional K D :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Algebra (RatFunc F) D := ((algebraMap K D).comp (algebraMap (RatFunc F) K)).toAlgebra
  let : IsScalarTower (RatFunc F) K D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FunctionField F D := functionField_tower F (K:=K) D
  let below (z : FinPrime D) := z.val.comap (algebraMap K D)
  have hs := (finite_poles F y).image below
  refine (hs.preimage (f := fun v : FinPrime K => v.val) Subtype.val_injective.injOn).subset ?_
  rintro v ⟨w,hw,hx⟩
  let u := w.comap D.val.toRingHom
  have hn : u ≠ ⊤ := by
    intro h
    apply hx
    change y ∈ u
    rw [h]
    exact ValuationSubring.mem_top _
  refine ⟨⟨u,hn⟩,hx,?_⟩
  change u.comap (algebraMap K D) = v.val
  unfold u
  rw [ValuationSubring.comap_comap, show D.val.toRingHom.comp (algebraMap K D) =
    algebraMap K (AlgebraicClosure K) from RingHom.ext D.val.commutes, hw]

theorem finite_movedByInertia (x : AlgebraicClosure K) :
    (movedByInertia x).Finite := by
  let : CompactSpace Gal(AlgebraicClosure K/K) := ag_compact K
  have ho : (Set.range fun σ : Gal(AlgebraicClosure K/K) => σ x).Finite :=
    (⟨_, gal_eval_lc K x⟩ : LocallyConstant Gal(AlgebraicClosure K/K) (AlgebraicClosure K)).range_finite
  refine ((finite_polesAbove F x).union
    (ho.biUnion (t:=fun z => polesAbove (z-x)⁻¹) fun _ _ => finite_polesAbove F _)).subset ?_
  rintro v ⟨w,hw,g,hg,hne⟩
  by_cases hx : x ∈ w
  · right
    refine Set.mem_biUnion (x := g.val x) ⟨g.val,rfl⟩ ⟨w,hw,?_⟩
    intro hi
    let a : w := ⟨x,hx⟩
    have he : residue w (g • a) = residue w a := by
      rw [ResidueField.residue_smul]
      change MulSemiringAction.toRingAut (w.decompositionSubgroup K) (ResidueField w) g = 1 at hg
      exact DFunLike.congr_fun hg (residue w a)
    have hu : IsUnit (g • a - a) := by
      apply IsUnit.of_mul_eq_one (⟨_,hi⟩ : w)
      apply Subtype.ext
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hne)
    exact (residue_ne_zero_iff_isUnit _).mpr hu (by rw [map_sub,he,sub_self])
  · exact Or.inl ⟨w,hw,hx⟩

variable {H : Type} [Group H] {ρ : Field.absoluteGaloisGroup K →* H}

theorem finite_ramification_lc (hc : IsLocallyConstant ρ) :
    {v : FinPrime K | ¬ Unramified ρ v}.Finite := by
  let U : Set Gal(AlgebraicClosure K/K) := {g | ρ g = 1}
  have hU : U ∈ 𝓝 1 := (hc.isOpen_fiber 1).mem_nhds (map_one ρ)
  rw [krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis K D
  refine (Set.finite_iUnion (fun i => finite_movedByInertia F (b i : AlgebraicClosure K))).subset ?_
  intro v hv
  by_contra hs
  apply hv
  intro w hw g hg
  have hall (i) : g.val (b i : AlgebraicClosure K) = (b i : AlgebraicClosure K) := by
    by_contra he
    exact hs (Set.mem_iUnion.mpr ⟨i,w,hw,g,hg,he⟩)
  apply hD
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : AlgebraicClosure K) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq,map_sum]
  simp only [map_smul,hall]

theorem finite_ramification [TopologicalSpace H] [DiscreteTopology H] (hc : Continuous ρ) :
    {v : FinPrime K | ¬ Unramified ρ v}.Finite := by
  exact finite_ramification_lc F ((IsLocallyConstant.of_discrete (id : H → H)).comp_continuous hc)

theorem finite_ramification_of_finite_range [TopologicalSpace H] [T1Space H] (hc : Continuous ρ)
    (hr : (Set.range ρ).Finite) : {v : FinPrime K | ¬ Unramified ρ v}.Finite := by
  let : Finite (Set.range ρ) := hr
  exact finite_ramification_lc F
    ((IsLocallyConstant.of_discrete (Subtype.val : Set.range ρ → H)).comp_continuous hc.rangeFactorization)

theorem exists_admissible_lc {p : ℕ} (hne : ringChar K ≠ p) (hc : IsLocallyConstant ρ) :
    ∃ S : Finset (Prime K), Admissible p ρ S := by
  classical
  obtain ⟨u⟩ := nonempty_prime F (K:=K)
  have hs := (finite_ramification_lc F hc).image (Sum.inl : FinPrime K → Prime K)
  refine ⟨insert (Sum.inl u) hs.toFinset, (admissible_over_finite_constants F hne).mpr
    ⟨Finset.insert_nonempty _ _, ?_⟩⟩
  intro v hv
  by_contra he
  exact hv (Finset.mem_insert_of_mem (hs.mem_toFinset.mpr ⟨v,he,rfl⟩))

theorem exists_admissible [TopologicalSpace H] [DiscreteTopology H] {p : ℕ}
    (hne : ringChar K ≠ p) (hc : Continuous ρ) : ∃ S : Finset (Prime K), Admissible p ρ S :=
  exists_admissible_lc F hne
    ((IsLocallyConstant.of_discrete (id : H → H)).comp_continuous hc)

theorem exists_admissible_of_finite_range [TopologicalSpace H] [T1Space H] {p : ℕ}
    (hne : ringChar K ≠ p) (hc : Continuous ρ) (hr : (Set.range ρ).Finite) :
    ∃ S : Finset (Prime K), Admissible p ρ S := by
  let : Finite (Set.range ρ) := hr
  exact exists_admissible_lc F hne
    ((IsLocallyConstant.of_discrete (Subtype.val : Set.range ρ → H)).comp_continuous hc.rangeFactorization)

#print axioms exists_admissible_of_finite_range
#print axioms finite_ramification_of_finite_range
#print axioms exists_admissible_lc
#print axioms exists_admissible
#print axioms finite_polesAbove
#print axioms finite_movedByInertia
#print axioms finite_ramification_lc
#print axioms finite_ramification
end GlobalProof
end
