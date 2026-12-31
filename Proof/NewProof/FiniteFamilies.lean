module

public import NewProof.LocalRealFamily
public import NewProof.LocalComplex
public import NewProof.MixedIntegral
public import NewProof.LocalCycle

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Continuity from the recorded finite reductions. The archimedean
rank is attached to the specified integral centre, so the two sign
multiplicities apply to every later conjugate. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded LiftingAudit
variable {G H R ι : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [CommRing R] [TopologicalSpace R] [Fintype ι] [DecidableEq ι]
    {I : Ideal R} {m w : ℕ} {A : G →* GL ι (trunc I m)} {δ : G →* Rˣ} {π : R}

theorem center_continuous [IsTopologicalGroup G] {D : Subgroup G}
    {σ : D →* GL ι R} (hi : IsAdic I) (hl : LocalLift D A δ σ) :
    Continuous σ := by
  have hval : Continuous (fun g => (σ g).val) := by
    apply continuous_matrix
    intro i j
    rw [continuous_iff_continuousAt]
    intro g
    apply ((hi.hasBasis_nhds ((σ g).val i j)).tendsto_right_iff).mpr
    intro n _
    filter_upwards [(hl.2 n).eventually_eq g] with y he
    have e : proj I n ((σ y).val i j) = proj I n ((σ g).val i j) :=
      congrArg (fun U : GL ι (trunc I n) => U.val i j) he
    exact ⟨_,Ideal.Quotient.eq.mp e,(add_comm _ _).trans (sub_add_cancel _ _)⟩
  refine Units.continuous_iff.mpr ⟨hval,?_⟩
  convert hval.comp continuous_inv using 1
  ext g
  simp only [Function.comp_apply,map_inv]

omit [TopologicalSpace R] in
theorem center_residue [IsLocalRing R]
    {D : Subgroup G} {σ : D →* GL ι R}
    {P : G →* GL ι (trunc (maximalIdeal R) m)} {ρ : G →* GL ι (ResidueField R)} {hm : 1 ≤ m}
    (hl : LocalLift D P δ σ)
    (hr : ∀ g, GeneralLinearGroup.map (res (maximalIdeal R) hm) (P g) = ρ g)
    (x : D) : GeneralLinearGroup.map (residue R) (σ x) = ρ x := by
  rw [← hr,← (hl.1 x).1]; rfl

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [IsTopologicalRing R]
    [T2Space H]

theorem two_signs (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (hp : Irreducible π) (hw : 0 < w) (h : Nat.card H = 2) (σ : H →* GL ι R) :
    ∃ a b d, a+b = Fintype.card ι ∧ w ≤ d ∧ Nonempty (Family π w d (2*a*b) σ) := by
  let : Finite H := Nat.finite_of_card_ne_zero (h.symm ▸ (by decide : (2:ℕ) ≠ 0))
  let : DiscreteTopology H := inferInstance
  obtain ⟨c,hc,_⟩ := (Nat.card_eq_two_iff' (1:H)).mp h
  have hall (g : H) : g = 1 ∨ g = c := by
    by_cases hg : g = 1
    · exact Or.inl hg
    · exact Or.inr (((Nat.card_eq_two_iff' (1:H)).mp h).unique hg hc)
  have hs : c*c = 1 := by rw [← pow_two,← h]; exact pow_card_eq_one'
  obtain ⟨_,s,_,d,hd,F⟩ := real_family E hp c hc hs hall σ w hw
  refine ⟨_,_,d,?_,hd,F⟩
  have eq := Fintype.card_subtype_compl (fun i => s i = true)
  have le := Fintype.card_subtype_le (fun i => s i = true)
  simp only [Bool.not_eq_true] at eq
  omega

#print axioms center_continuous
#print axioms two_signs
end NewProof.Number
end
