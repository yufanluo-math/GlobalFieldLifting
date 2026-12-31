module

public import NewProof.LocalSigns
public import TheOriginalDyadicResidualInvolutionLiftsWithEachAllowedDeterminant433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The archimedean contribution to §4.1. At p=2 every allowed
multiplicity of the negative eigenvalue works. For odd primes a single
application of the averaging lift gives the Teichmüller determinant. -/
noncomputable section
namespace NewProof.Local
open Matrix Module IsLocalRing LiftingAudit.NumberField

variable {G E R ι : Type} [Group G] [Group E] [CommRing R] [IsLocalRing R]
  [Fintype ι] [DecidableEq ι]

theorem involution_representation (h : Nat.card G = 2) (c : G) (hc : c ≠ 1) (X : E)
    (hs : X*X = 1) : ∃ U : G →* E, U c = X := by
  classical
  have hall (g : G) : g = 1 ∨ g = c := by
    by_cases hg : g = 1
    · exact Or.inl hg
    · exact Or.inr (((Nat.card_eq_two_iff' (1:G)).mp h).unique hg hc)
  have hs' : c*c = 1 := by rw [← pow_two,← h]; exact pow_card_eq_one'
  let f := fun g : G => if g = 1 then (1:E) else X
  have hm (g y) : f (g*y) = f g * f y := by
    rcases hall g with rfl|rfl <;> rcases hall y with rfl|rfl <;> simp [f,hc,hs,hs']
  exact ⟨MonoidHom.mk' f hm,show f c = X from if_neg hc⟩

variable [TopologicalSpace G] [T1Space G] [TopologicalSpace R]

def pairsCount (A : GL ι (ResidueField R)) : ℕ :=
  finrank (ResidueField R) (LinearMap.range (toLin' A.val - LinearMap.id))

omit [TopologicalSpace R] in
theorem pairsCount_le [CharP (ResidueField R) 2] {A : GL ι (ResidueField R)} (hs : A*A = 1) :
    pairsCount A ≤ Fintype.card ι - pairsCount A := by
  have he : A.val*A.val = 1 := congrArg Units.val hs
  have hsq (x : ι → ResidueField R) : toLin' A.val (toLin' A.val x) = x := by
    change A.val *ᵥ (A.val *ᵥ x) = x
    rw [mulVec_mulVec,he,one_mulVec]
  obtain ⟨m,r,_,hm,hr,_⟩ := theOriginalDyadicInvolutionHasItsPairAndFixedLineBasis433 _ hsq
  rw [finrank_fintype_fun_eq_card] at hr
  unfold pairsCount
  omega

theorem real_dyadic [CharP (ResidueField R) 2] (h : Nat.card G = 2) (c : G) (hc : c ≠ 1)
    (A : G →* GL ι (ResidueField R)) (t : (ResidueField R)ˣ →* Rˣ)
    (b : ℕ) (hl : pairsCount (A c) ≤ b) (hu : b ≤ Fintype.card ι - pairsCount (A c)) :
    ∃ (U : G →* GL ι R) (s : G →* ℤˣ), Continuous U ∧ IsLocallyConstant s ∧
      s c = (-1:ℤˣ)^b ∧ ∀ g, GeneralLinearGroup.map (residue R) (U g) = A g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (A g)) * signCast R (s g) := by
  let : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (by decide))
  have sq : A c*A c = 1 := by rw [← map_mul,← pow_two,← h,pow_card_eq_one',map_one]
  obtain ⟨B,hB,hr,hd⟩ :=
    theOriginalDyadicResidualInvolutionLiftsWithEachAllowedDeterminant433 (A c) sq b hl hu
  obtain ⟨U,hU⟩ := involution_representation h c hc B hB
  obtain ⟨s,hs⟩ := involution_representation h c hc ((-1:ℤˣ)^b)
    (by rw [← mul_pow,neg_mul_neg,one_mul,one_pow])
  have hdet : GeneralLinearGroup.det (A c) = 1 := by
    have hd' : (A c).val.det^2 = 1 :=
      congrArg Units.val (show GeneralLinearGroup.det (A c)^2 = 1 by
        rw [pow_two,← map_mul,sq,map_one])
    apply Units.ext
    rcases sq_eq_one_iff.mp hd' with he|he
    · exact he
    rw [show (GeneralLinearGroup.det (A c)).val = -1 from he]
    change -(1:ResidueField R) = 1
    rw [neg_eq_iff_add_eq_zero,one_add_one_eq_two]
    exact_mod_cast CharP.cast_eq_zero (ResidueField R) 2
  refine ⟨U,s,continuous_of_discreteTopology,IsLocallyConstant.of_discrete s,hs,fun g => ?_⟩
  by_cases hg : g = 1
  · simp [hg]
  have he := ((Nat.card_eq_two_iff' (1:G)).mp h).unique hg hc
  rw [he,hU,hs,hr,hdet,map_one,one_mul,map_pow,signCast_neg_one]
  exact ⟨rfl,Units.ext hd⟩

variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p] [IsAdicComplete (maximalIdeal R) R]

theorem archimedean_lift (h : Nat.card G = 1 ∨ Nat.card G = 2)
    (A : G →* GL ι (ResidueField R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val) :
    ∃ (U : G →* GL ι R) (s : G →* ℤˣ), Continuous U ∧ IsLocallyConstant s ∧
      (p ≠ 2 → s = 1) ∧ ∀ g, GeneralLinearGroup.map (residue R) (U g) = A g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (A g)) * signCast R (s g) := by
  by_cases h2 : p = 2 ∧ Nat.card G = 2
  · obtain ⟨rfl,hc⟩ := h2
    obtain ⟨c,hc',_⟩ := (Nat.card_eq_two_iff' (1:G)).mp hc
    have sq : A c*A c = 1 := by rw [← map_mul,← pow_two,← hc,pow_card_eq_one',map_one]
    obtain ⟨U,s,hU,hs,_,hr⟩ := real_dyadic hc c hc' A t _ le_rfl (pairsCount_le sq)
    exact ⟨U,s,hU,hs,fun hn => (hn rfl).elim,hr⟩
  · let : Finite G := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype G := Fintype.ofFinite G
    have hp : ¬ p ∣ Fintype.card G := by
      rw [Fintype.card_eq_nat_card]
      rcases h with e|e
      · rw [e]; exact (Fact.out : p.Prime).not_dvd_one
      rw [e]
      intro hd
      exact h2 ⟨((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
        (Fact.out : p.Prime).ne_one,e⟩
    have hu := unit_of_order_prime_to R hp
    obtain ⟨U,hU⟩ := prime_to_p_teich
      (show hu.unit⁻¹.val * (Fintype.card G:R) = 1 from hu.unit.inv_val) t ht A
    exact ⟨U,1,continuous_of_discreteTopology,IsLocallyConstant.of_discrete _,fun _ => rfl,
      fun g => ⟨(hU g).1,by simpa using (hU g).2⟩⟩

end NewProof.Local
