module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Tactic

@[expose] public section


namespace ActualFramedChebotarev

open Algebra IsDedekindDomain Ideal

variable (A B K L : Type*) [CommRing A] [IsDedekindDomain A] [CommRing B]
  [Field K] [Field L] [Algebra A B] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
  [IsIntegralClosure B A L] [FiniteDimensional K L]

/-- A framed arithmetic Frobenius for the actual Galois automorphism of the
finite extension: the chosen prime upstairs is unramified and the automorphism
acts on its residue classes by the arithmetic norm power. -/
def AtPrime (v : HeightOneSpectrum A) (P : Ideal.primesOver v.asIdeal B)
    (g : L ≃ₐ[K] L) : Prop :=
  Ideal.ramificationIdx' v.asIdeal P.1 = 1 ∧
    ∀ x : B, Ideal.Quotient.mk P.1 (galRestrict A K L B g x) =
      (Ideal.Quotient.mk P.1 x) ^ Nat.card (A ⧸ v.asIdeal)

omit [IsDedekindDomain A] in
/-- Framing an unramified prime by conjugation conjugates the arithmetic
Frobenius element. Both the upper prime and the residue map are actual
ideal-theoretic Mathlib objects. -/
theorem atPrime_conjugate {v : HeightOneSpectrum A}
    {P : Ideal.primesOver v.asIdeal B} {g : L ≃ₐ[K] L}
    (h : AtPrime A B K L v P g) (c : L ≃ₐ[K] L) :
    AtPrime A B K L v (c • P) (c * g * c⁻¹) := by
  let α := galRestrict A K L B c
  let β := galRestrict A K L B g
  obtain ⟨he, hf⟩ := h
  constructor
  · rw [Ideal.coe_smul_primesOver_eq_map_galRestrict K L, Ideal.ramificationIdx'_map_eq]
    exact he
  · intro x
    have hnorm := hf (α.symm x)
    rw [← map_pow] at hnorm
    have hmem := Ideal.Quotient.eq.mp hnorm
    have hm := Ideal.mem_map_of_mem α hmem
    rw [← map_pow]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.coe_smul_primesOver_eq_map_galRestrict K L]
    change α (β (α.symm x) - (α.symm x) ^ Nat.card (A ⧸ v.asIdeal)) ∈ Ideal.map α P.1 at hm
    rw [map_sub, map_pow, α.apply_symm_apply] at hm
    rw [map_mul, map_mul, map_inv]
    exact hm

omit [IsDedekindDomain A] in
/-- Ordinary Chebotarev in a finite Galois field, stated with IsConj,
provides an actual prime above the chosen finite prime with the exact,
prescribed automorphism as its arithmetic Frobenius. Every forbidden
base prime remains excluded. -/
theorem framed_from_conjugacy (avoid : Set (HeightOneSpectrum A))
    (standard : ∀ g : L ≃ₐ[K] L, ∃ v ∉ avoid,
      ∃ (P : Ideal.primesOver v.asIdeal B) (a : L ≃ₐ[K] L),
        AtPrime A B K L v P a ∧ IsConj a g) :
    ∀ g : L ≃ₐ[K] L, ∃ v ∉ avoid, ∃ P : Ideal.primesOver v.asIdeal B,
      AtPrime A B K L v P g := by
  intro g
  obtain ⟨v, hv, P, a, ha, hag⟩ := standard g
  obtain ⟨c, hc⟩ := isConj_iff.mp hag
  exact ⟨v, hv, c • P, hc ▸ atPrime_conjugate A B K L ha c⟩

/-- Transport the framed relation into the exact finite joint quotient via
its Galois identification. The same choice of prime remains unramified. -/
def FrobeniusInImage {H : Type*} [Group H]
    (image : (L ≃ₐ[K] L) ≃* H) (avoid : Set (HeightOneSpectrum A))
    (v : HeightOneSpectrum A) (g : H) : Prop :=
  v ∉ avoid ∧ ∃ P : Ideal.primesOver v.asIdeal B, AtPrime A B K L v P (image.symm g)

omit [IsDedekindDomain A] in
/-- The Chebotarev premise of the assembled Lemma 7.4 follows from the
ordinary conjugacy-class statement on the finite field extension. -/
theorem image_framed_chebotarev {H : Type*} [Group H]
    (image : (L ≃ₐ[K] L) ≃* H) (avoid : Set (HeightOneSpectrum A))
    (standard : ∀ g : L ≃ₐ[K] L, ∃ v ∉ avoid,
      ∃ (P : Ideal.primesOver v.asIdeal B) (a : L ≃ₐ[K] L),
        AtPrime A B K L v P a ∧ IsConj a g) :
    ∀ g : H, ∃ v, FrobeniusInImage A B K L image avoid v g := by
  intro g
  obtain ⟨v, hv, P, hf⟩ := framed_from_conjugacy A B K L avoid standard (image.symm g)
  exact ⟨v, hv, P, hf⟩

#print axioms atPrime_conjugate
#print axioms image_framed_chebotarev

end ActualFramedChebotarev
