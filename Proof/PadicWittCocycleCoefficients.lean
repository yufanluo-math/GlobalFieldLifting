module

public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section


/-! The actual p-adic scalar map into Witt vectors is continuous for
the adic topology. Its reduction is the literal finite-field scalar
map, as needed when combining elementary Kummer cocycles. -/

noncomputable section

namespace LiftingAudit

open Topology

variable (p : ℕ) [Fact p.Prime]

theorem padicInt_isAdic_prime :
    IsAdic (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
  rw [isAdic_iff]
  have he (r : ℕ) : ((Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) ^ r : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-(r : ℤ))) := by
    ext x
    rw [Ideal.span_singleton_pow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x r).symm.trans
      (by rw [Metric.mem_closedBall, dist_zero_right])
  constructor
  · intro r
    rw [he]
    exact IsUltrametricDist.isOpen_closedBall _
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  · intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨r, ?_⟩
    rw [he]
    intro x hx
    exact hball (lt_of_le_of_lt hx hr)

theorem padicScalar_continuous {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (hR : IsAdic (Ideal.span ({(p : R)} : Set R)))
    (f : ℤ_[p] →+* R) : Continuous f := by
  apply continuous_of_continuousAt_zero (f := f.toAddMonoidHom)
  change ContinuousAt f 0
  rw [ContinuousAt, map_zero, (padicInt_isAdic_prime p).hasBasis_nhds_zero.tendsto_iff
    hR.hasBasis_nhds_zero]
  intro n _
  refine ⟨n, trivial, ?_⟩
  intro x hx
  change x ∈ Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) ^ n at hx
  change f x ∈ Ideal.span ({(p : R)} : Set R) ^ n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
  simpa only [map_pow, map_natCast] using map_dvd f hx

theorem padicScalar_charP_reduction {k : Type*} [Field k] [CharP k p] (f : ℤ_[p] →+* k)
    (x : ℤ_[p]) : f x = (ZMod.castHom (dvd_refl p) k) (PadicInt.toZMod x) := by
  let a := PadicInt.toZMod x
  have hx : x - (a.val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val]
    exact sub_self a
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  have h := congrArg f hy
  simp only [map_sub, map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul] at h
  exact (sub_eq_zero.mp h).trans
    ((congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.natCast_zmod_val a)).symm.trans (map_natCast _ _)).symm

def padicScalarWitt {k : Type*} [Field k] [CharP k p] : ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.fromPadicInt p)

theorem padicScalarWitt_reduction {k : Type*} [Field k] [CharP k p] (x : ℤ_[p]) :
    WittVector.constantCoeff (p := p) (padicScalarWitt p x) =
      (ZMod.castHom (dvd_refl p) k) (PadicInt.toZMod x) :=
  padicScalar_charP_reduction p ((WittVector.constantCoeff (p := p)).comp (padicScalarWitt p)) x

#print axioms padicInt_isAdic_prime
#print axioms padicScalar_continuous
#print axioms padicScalarWitt_reduction

end LiftingAudit
