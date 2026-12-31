module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactDetOnePowerGenerators
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.Quotient

@[expose] public section


/-! The actual induced topology on the determinant-one matrix subgroup
has the congruence kernels as a neighborhood basis at the identity. -/

namespace LiftingAudit

open Filter Set Topology Matrix
open scoped Topology

private theorem finitePi_uniformBasis {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (x : ι → X) (S : ι → ℕ → Set X)
    (hS : ∀ i, (𝓝 (x i)).HasBasis (fun _ : ℕ => True) (S i))
    (hmono : ∀ i, Antitone (S i)) :
    (𝓝 x).HasBasis (fun _ : ℕ => True) fun n => {y | ∀ i, y i ∈ S i n} := by
  rw [nhds_pi]
  have h := Filter.hasBasis_pi_same_index hS (fun I k hI _ => by
    classical
    refine ⟨hI.toFinset.sup k, trivial, fun i hi => hmono i ?_⟩
    exact Finset.le_sup (f := k) (hI.mem_toFinset.mpr hi))
  refine h.to_hasBasis (fun ⟨I, n⟩ hs => ⟨n, trivial, ?_⟩)
    (fun n _ => ⟨(Set.univ, n), ⟨Set.toFinite _, trivial⟩, ?_⟩)
  · intro y hy i _
    exact hy i
  · intro y hy i
    exact hy i (Set.mem_univ _)

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)

local notation "I" => principalAdicIdeal (p : R)
local notation "M" => Matrix ι ι R
local notation "H" => deepDetOne (R := R) (ι := ι) p

omit [TopologicalSpace R] [IsTopologicalRing R] in
private theorem mem_adic_translate_iff (D : Ideal R) (a x : R) :
    x ∈ (a + ·) '' (D : Set R) ↔ x - a ∈ D := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    change z ∈ D at hz
    simpa only [add_sub_cancel_left] using hz
  · intro hx
    refine ⟨x - a, hx, ?_⟩
    change a + (x - a) = x
    rw [add_comm, sub_add_cancel]

omit [DecidableEq ι] [IsTopologicalRing R] in
private theorem matrixBall_hasBasis (h : IsAdic I) (A : M) :
    (𝓝 A).HasBasis (fun _ : ℕ => True) fun n =>
      {B : M | ∀ i j, B i j - A i j ∈ I ^ n} := by
  have hR (a : R) : (𝓝 a).HasBasis (fun _ : ℕ => True) fun n => {b | b - a ∈ I ^ n} :=
    (h.hasBasis_nhds a).congr (fun _ => Iff.rfl) fun _ _ =>
      Set.ext fun b => mem_adic_translate_iff _ a b
  have mono (a : R) : Antitone (fun n : ℕ => {b : R | b - a ∈ I ^ n}) :=
    fun _ _ hnm _ hb => Ideal.pow_le_pow_right hnm hb
  apply finitePi_uniformBasis A (fun i n => {r | ∀ j, r j - A i j ∈ I ^ n})
  · intro i
    exact finitePi_uniformBasis (A i) (fun j n => {r | r - A i j ∈ I ^ n})
      (fun j => hR (A i j)) (fun j => mono (A i j))
  · intro i n m hnm r hr j
    exact mono (A i j) hnm (hr j)

omit [TopologicalSpace R] [IsTopologicalRing R] in
private theorem detOnePowerLevel_one_iff (n : ℕ) (g : GL ι R) :
    detOnePowerLevel (ι := ι) p n g = 1 ↔ ∀ i j, g.val i j - (1 : M) i j ∈ I ^ n := by
  constructor
  · intro h i j
    have hentry := congrArg (fun X : GL ι (PrincipalAdicQuotient (p : R) n) => X.val i j) h
    change principalAdicMk (p : R) n (g.val i j) =
      (1 : Matrix ι ι (PrincipalAdicQuotient (p : R) n)) i j at hentry
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hentry]
    have h1 := congrArg (fun X : Matrix ι ι (PrincipalAdicQuotient (p : R) n) => X i j)
      (map_one (principalAdicMk (p : R) n).mapMatrix)
    change principalAdicMk (p : R) n ((1 : M) i j) = _ at h1
    rw [h1, sub_self]
  · intro h
    apply GeneralLinearGroup.ext
    intro i j
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (h i j)
    change principalAdicMk (p : R) n (g.val i j - (1 : M) i j) = 0 at he
    rw [map_sub, sub_eq_zero] at he
    have h1 := congrArg (fun X : Matrix ι ι (PrincipalAdicQuotient (p : R) n) => X i j)
      (map_one (principalAdicMk (p : R) n).mapMatrix)
    exact he.trans h1

omit [IsTopologicalRing R] in
theorem deepDetOneLayer_hasBasis (h : IsAdic I) :
    (𝓝 (1 : H)).HasBasis (fun _ : ℕ => True) fun n =>
      (deepDetOneLayer (R := R) (ι := ι) p n : Set H) := by
  let e : M × Mᵐᵒᵖ ≃ₜ M × M :=
    (Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm
  let f : H → M × M := fun g => e (Units.embedProduct M g.val)
  have hf : IsInducing f :=
    e.isInducing.comp (Units.isInducing_embedProduct.comp IsInducing.subtypeVal)
  let V (n : ℕ) := {B : M | ∀ i j, B i j - (1 : M) i j ∈ I ^ n}
  have hb := (matrixBall_hasBasis p h (1 : M)).prod_self
  rw [hf.nhds_eq_comap]
  change (comap f (𝓝 ((1 : M), (1 : M)))).HasBasis _ _
  rw [nhds_prod_eq]
  have hB (n : ℕ) : f ⁻¹' (V (n + 2) ×ˢ V (n + 2)) =
      (deepDetOneLayer (R := R) (ι := ι) p n : Set H) := by
    ext g
    change (g.val.val ∈ V (n + 2) ∧ g.val⁻¹.val ∈ V (n + 2)) ↔
      detOnePowerLevel (ι := ι) p (n + 2) g.val = 1
    have hb' (x : GL ι R) : x.val ∈ V (n + 2) ↔ detOnePowerLevel (ι := ι) p (n + 2) x = 1 :=
      (detOnePowerLevel_one_iff p (n + 2) x).symm
    rw [hb' g.val, hb' g.val⁻¹, map_inv]
    simp
  apply (hb.comap f).to_hasBasis
  · intro n _
    refine ⟨n, trivial, ?_⟩
    rw [← hB n]
    rintro g ⟨hg, hi⟩
    exact ⟨fun i j => Ideal.pow_le_pow_right (show n ≤ n + 2 by omega) (hg i j),
      fun i j => Ideal.pow_le_pow_right (show n ≤ n + 2 by omega) (hi i j)⟩
  · intro n _
    exact ⟨n + 2, trivial, (hB n).le⟩

theorem deepDetOne_exists_finite_topological_generators_dvr [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (hp : (p : R) ≠ 0) (hres : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (h : IsAdic (IsLocalRing.maximalIdeal R)) (i₀ : ι) :
    ∃ S : Finset H, (Subgroup.closure (S : Set H)).topologicalClosure = ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hI : I ≠ ⊥ := fun h0 => hp (Ideal.span_singleton_eq_bot.mp h0)
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at he
  have hmax : I ≤ IsLocalRing.maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hres
  have he₀ : 0 < e := by
    by_contra! hzero
    rw [he, Nat.eq_zero_of_le_zero hzero, pow_zero, Ideal.one_eq_top] at hmax
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique hmax)
  have hpAdic : IsAdic I := he ▸ is_ideal_adic_pow h he₀
  let : Finite (PrincipalAdicQuotient (p : R) 3) := IsLocalRing.finite_quotient_iff.mpr
    ⟨e * 3, by rw [he, pow_mul]⟩
  exact deepDetOne_exists_finite_topological_generators p hp hres i₀ (deepDetOneLayer_hasBasis p hpAdic)

#print axioms deepDetOneLayer_hasBasis
#print axioms deepDetOne_exists_finite_topological_generators_dvr

end LiftingAudit
