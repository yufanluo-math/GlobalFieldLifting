module

public import NewProof.AuxTameRealize
public import NewProof.AuxTameMove

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Integral representations in the fixed neighbourhood
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix Local LiftingAudit IsLocalRing
variable {I R G : Type} [Fintype I] [DecidableEq I] [CommRing R]
    [Group G] [TopologicalSpace G] [TopologicalSpace R] {φ τ : G}
    {π y : R} {a r s d p q : ℕ} {i j : I} {h : i ≠ j} {x : I → Rˣ}
    {σ : G →* GL I R}

def members (π : R) (d q : ℕ) (x : I → Rˣ) (h : i ≠ j) (y : R) (φ τ : G) :
    Set (G →* GL I R) :=
  {σ | Continuous σ ∧ (∀ g, GeneralLinearGroup.det (σ g) = 1) ∧
    ∃ B : Box π d q x h y, σ φ = B.F ∧ σ τ = B.T}

omit [TopologicalSpace G] [TopologicalSpace R] in
theorem coord_cob (B : Box π d q x h y) (s : ℕ) (hf : σ φ = B.F) (ht : σ τ = B.T)
    (U : Matrix I I R) : matrixCobound σ U ∘ gen φ τ ∈ B.L s := by
  have he : matrixCobound σ U ∘ gen φ τ = pair (cob B.F U) (cob B.T U) := by
    funext l
    cases l
    · change cob (σ φ) U = cob B.F U
      rw [hf]
    · change cob (σ τ) U = cob B.T U
      rw [ht]
  rw [he]
  exact rotated_cob B.P (π^s) B.v h B.b U

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [TopologicalSpace R] in
theorem residue_near {U V : GL I R} (hπ : Irreducible π) (hd : 0 < d)
    (he : red π d U = red π d V) :
    GeneralLinearGroup.map (residue R) U = GeneralLinearGroup.map (residue R) V := by
  apply GeneralLinearGroup.ext
  intro k l
  change residue R (U.val k l) = residue R (V.val k l)
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
  have hdvd : π^1 ∣ U.val k l - V.val k l :=
    scalar_eq.mp ((GeneralLinearGroup.ext_iff _ _).mp (red_weaken (show 1 ≤ d from hd) he) k l)
  rwa [pow_one] at hdvd

variable [IsTopologicalGroup G] [Finite (ResidueField R)] [IsAdicComplete (principalAdicIdeal π) R]

theorem member_of_box (u : PrimaryTame ⊥ φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (hd : 0 < d) (hy : y ∈ maximalIdeal R) (B : Box π d q x h y) :
    ∃ σ ∈ members π d q x h y φ τ, σ φ = B.F ∧ σ τ = B.T := by
  have ht : GeneralLinearGroup.map (residue R) B.T = 1 := by
    rw [residue_near hπ hd B.nearT]
    apply Units.ext
    change (residue R).mapMatrix (Y h y).val = 1
    rw [Y_val,map_add,map_one,map_smul_matrix,(residue_eq_zero_iff _).mpr hy,zero_smul,add_zero]
  obtain ⟨σ,hc,hdet,hf,ht'⟩ := integral_pair u hπ hi hp B.F B.T B.detF B.detT ht B.relation
  exact ⟨σ,⟨hc,hdet,B,hf,ht'⟩,hf,ht'⟩

theorem correct_from_box (u : PrimaryTame ⊥ φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (hd : 0 < d) (hy : y ∈ maximalIdeal R) (B : Box π d q x h y)
    (hf : σ φ = B.F) (ht : σ τ = B.T)
    (ha : s+d ≤ a) (hr : 2*s+r ≤ a) (z : Cochain Bool I R) (hz : z ∈ B.L s) :
    ∃ σ' ∈ members π d q x h y φ τ, CorrectsOn π a r (gen φ τ) z σ σ' := by
  have hm : π ∈ maximalIdeal R := by simp [hπ.maximalIdeal_eq]
  obtain ⟨C,hF,hT⟩ := B.move hm hd ha hr hz
  obtain ⟨σ',hσ',hf',ht'⟩ := member_of_box u hπ hi hp hd hy C
  refine ⟨σ',hσ',?_⟩
  rintro (_|_)
  · rw [gen,hf,hf']
    exact hF
  · rw [gen,ht,ht']
    exact hT

#print axioms member_of_box
#print axioms correct_from_box
end NewProof.AuxTame
