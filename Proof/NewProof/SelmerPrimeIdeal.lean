module

public import NewProof.SelmerDrop

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

/-! Scalar depth bounds and the actual evaluation ideals in Lemma 10.5. -/
noncomputable section
namespace NewProof.Selmer
open IsLocalRing IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {π : R} {W c e : ℕ}

abbrev trunc (π : R) {n m : ℕ} (h : n ≤ m) : Coeff π m →+* Coeff π n :=
  Ideal.Quotient.factorPow (Ideal.span {π}) h

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma trunc_mk_zero_iff {n : ℕ} (h : n ≤ W) (x : R) :
    trunc π h (Ideal.Quotient.mk _ x) = 0 ↔ π ^ n ∣ x := by
  change Ideal.Quotient.mk ((Ideal.span {π}) ^ n) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- The small quotient detects exactly a bounded exponent of the
evaluation submodule, with no freeness hypothesis on its source. -/
lemma ideal_of_detected (hπ : Irreducible π) (h : c+1 ≤ W)
    (M : Submodule R (Coeff π W)) (x : Coeff π W) (hx : x ∈ M)
    (nz : trunc π h x ≠ 0) :
    ∃ u ≤ c, M = layer π u ⊤ := by
  let mk := ((Ideal.span {π} : Ideal R) ^ W).mkQ
  let I : Ideal R := M.comap mk
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∈ I := hx
  have not_dvd := mt (trunc_mk_zero_iff h a).mpr nz
  have ne : I ≠ ⊥ := by
    intro he
    rw [he] at ha
    change a = 0 at ha
    exact not_dvd (by rw [ha]; exact dvd_zero _)
  obtain ⟨u, hu⟩ := ideal_eq_span_pow_irreducible ne hπ
  have au : π ^ u ∣ a := Ideal.mem_span_singleton.mp (hu ▸ ha)
  have le : u ≤ c := by
    by_contra! hl
    exact not_dvd ((pow_dvd_pow π hl).trans au)
  refine ⟨u,le,?_⟩
  ext y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  constructor
  · intro hb
    have hb' : b ∈ I := hb
    rw [hu, Ideal.mem_span_singleton] at hb'
    obtain ⟨d, rfl⟩ := hb'
    exact ⟨mk d, Submodule.mem_top, (map_smul mk (π ^ u) d).symm⟩
  · rintro ⟨y, _, hy⟩
    rw [← hy]
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
    change π ^ u • mk d ∈ M
    rw [← map_smul]
    change π ^ u * d ∈ I
    rw [hu, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

/-- Multiplication by two costs at most e digits. This is uniform
including residue characteristic two. -/
lemma two_dvd_ramification (hπ : Irreducible π) {p : ℕ} [CharP (ResidueField R) p]
    (hp : p.Prime) (he : addVal R (p : R) = e) : (2 : R) ∣ π ^ e := by
  have two : (2 : R) ∣ (p : R) := by
    by_cases unit : IsUnit (2 : R)
    · exact unit.dvd
    have mem : (2 : R) ∈ maximalIdeal R := by
      by_contra hn
      exact unit (notMem_maximalIdeal.mp hn)
    have hz := (residue_eq_zero_iff (2 : R)).mpr mem
    rw [map_ofNat] at hz
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ResidueField R) p 2).mp (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact (hp.ne_one h).elim
    · rw [h, Nat.cast_ofNat]
  refine dvd_trans two ?_
  rw [← addVal_le_iff_dvd, he, hπ.addVal_pow]

omit [IsDiscreteValuationRing R] in
/-- A scalar visible modulo π^(c+1) still has nonzero double
modulo π^(c+e+1). -/
theorem double_visible (hπ : Irreducible π) (cost : (2 : R) ∣ π ^ e)
    (high : c+e+1 ≤ W) (x : Coeff π W) (nz : trunc π (show c+1 ≤ W by omega) x ≠ 0) :
    2 • trunc π high x ≠ 0 := by
  intro hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h2 := (trunc_mk_zero_iff (π := π) high (2*a)).mp (by
    rw [map_mul, map_ofNat, map_mul, map_ofNat, two_mul]
    exact (two_nsmul _).symm.trans hz)
  have he := h2.trans (mul_dvd_mul_right cost a)
  rw [show c+e+1 = e+(c+1) by omega, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero e hπ.ne_zero)] at he
  exact nz ((trunc_mk_zero_iff _ a).mpr he)

#print axioms ideal_of_detected
#print axioms two_dvd_ramification
#print axioms double_visible
end NewProof.Selmer
