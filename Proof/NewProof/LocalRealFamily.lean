module

public import NewProof.LocalRealLattice

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 9.2 at real places. The family consists of integral conjugates
by matrices congruent to the identity through the width. The correction
uses an exponent t with 2 dividing πᵗ, including at dyadic places. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing LiftingAudit

variable {R G ι : Type} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  {π : R} {w t a r : ℕ} {σ : G →* GL ι R} {c : G}

theorem buffered_correction {S : Set (G →* GL ι R)}
    {Z : Submodule R (G → principalTraceZero ι R)} (fit : r ≤ a)
    (hc : bufferedIntegralRealizes433 π S a r fit (reducedLocalMatrixLattice433 π Z r : Set _))
    (hs : σ ∈ S) {z : Cochain G ι R} (hz : z ∈ Z.map rawMatrix) :
    ∃ τ ∈ S, Corrects π a r z σ τ := by
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨τ,ht,he⟩ := hc σ hs (localMatrixLatticeReduction433 π Z r ⟨v,hv⟩) ⟨⟨v,hv⟩,rfl⟩
  refine ⟨τ,ht,?_⟩
  intro g
  apply (correctionRatio_eq_exp fit _ _).mp
  exact (mul_inv_eq_iff_eq_mul.mpr (he g).symm)

variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]

theorem Lattice.constant_conjugate (Z : Lattice π t σ) {U : GL ι R}
    (hu : GeneralLinearGroup.map (principalAdicMk π w) U = 1) (hr : r ≤ w) :
    modCochain π r '' ((Z.conjugate U).Z : Set (Cochain G ι R)) =
      modCochain π r '' (Z.Z : Set (Cochain G ι R)) := by
  have he : GeneralLinearGroup.map (principalAdicMk π r) U = 1 :=
    (congrArg (GeneralLinearGroup.map (principalAdicReduce π hr)) hu).trans (map_one _)
  have hi : (Frame.cochains (G := G) (1 : GL ι (PrincipalAdicQuotient π r)) : _ → _) = id := by
    funext z g
    change (1 : GL ι _).val * z g * (1 : GL ι _)⁻¹.val = z g
    rw [inv_one, Units.val_one, one_mul, mul_one]
  exact (Frame.image U π r Z.Z).trans (by rw [he,hi,Set.image_id])

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [DiscreteTopology G]

theorem real_family_of_rank (hp : Irreducible π) (hs : c*c = 1)
    (hg : ∀ g, g = 1 ∨ g = c)
    (hd : Module.finrank R (integralRealInvolutionLattice433 c σ) = t)
    (w : ℕ) (hw : 0 < w) : ∃ d, w ≤ d ∧ Nonempty (Family π w d t σ) := by
  obtain ⟨e,b,hb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (x := (2 : R)) two_ne_zero hp
  have he : (2 : R) * b⁻¹.val = π^e := by
    rw [hb,mul_right_comm,Units.mul_inv,one_mul]
  have hm : π ∈ maximalIdeal R := (mem_maximalIdeal π).mpr hp.not_isUnit
  let S := {τ : G →* GL ι R | ∃ U : GL ι R,
    principalIntegralMatrixLevel433 π w U = 1 ∧ τ = reframeIntegralLocalRepresentation433 U σ}
  obtain ⟨hc,hdet,hcon,hcorr⟩ :=
    theOriginalRealInvolution_hasItsFixedDeterminantStationaryFamily433 π hm c hg σ w e hw _ he
  let Z := realLattice hp.ne_zero hs hg hd
  refine ⟨w+e,Nat.le_add_right w e,⟨{
    deep := Nat.le_add_right w e
    members := S
    center := hc
    continuous := fun τ h => (hdet τ h).1
    det := fun τ h g => DFunLike.congr_fun (hdet τ h).2 g
    congr := hcon
    lattice := Z
    constant := ?_
    correct := ?_ }⟩⟩
  · rintro _ ⟨U,hu,rfl⟩
    exact ⟨Z.conjugate U,fun _ hr => Z.constant_conjugate hu hr⟩
  · intro τ hτ a ha r hr z hz
    have fit := hr.trans ((Nat.le_add_right w e).trans ha)
    exact buffered_correction fit (hcorr r hr a ha fit) hτ hz

theorem real_family (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (hp : Irreducible π) (c : G) (hne : c ≠ 1) (hs : c*c = 1)
    (hg : ∀ g, g = 1 ∨ g = c) (σ : G →* GL ι R) (w : ℕ) (hw : 0 < w) :
    ∃ (b : Module.Basis ι E (ι → E)) (s : ι → Bool),
      (∀ i, ((GeneralLinearGroup.map (algebraMap R E)) (σ c)).val.mulVecLin (b i) =
        (if s i then (1 : E) else -1) • b i) ∧
      ∃ d, w ≤ d ∧ Nonempty (Family π w d
        (2 * Fintype.card {i : ι // s i = true} * Fintype.card {i : ι // s i = false}) σ) := by
  obtain ⟨b,s,hb,hd⟩ := theSameRealIntegralInvolutionLattice_hasItsOriginalSignatureRank433
    (two_ne_zero : (2 : E) ≠ 0) c hne hs hg σ
  exact ⟨b,s,hb,real_family_of_rank hp hs hg hd w hw⟩

#print axioms real_family
end NewProof.Local
