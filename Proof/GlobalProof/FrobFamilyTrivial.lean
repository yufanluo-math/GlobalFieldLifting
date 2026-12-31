module

public import GlobalProof.FrobFamilyInterval

@[expose] public section


/-!
# Only the lower estimate is needed for triviality of conjugation

Compare AuxTameTrivial. The hypothesis on the ratios here is divisibility.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof NewProof.AuxTame Matrix LiftingAudit IsDiscreteValuationRing
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

open NewProof.Local
variable {I R G : Type} [Fintype I] [DecidableEq I] [CommRing R]
    {π : R} {s r p q : ℕ} {i j : I} {h : i ≠ j} {x : I → Rˣ}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {φ τ : G} {σ : G →* GL I R}

theorem lower_cob_zero (hx : Lower (π^s) x) (hr : r ≤ s) (U : Matrix I I R) :
    readM π r (cob (X x) U) = 0 := by
  ext a b
  change principalAdicMk π r (cob (X x) U a b) = 0
  by_cases he : a = b
  · subst b
    rw [cob_X_diag,map_zero]
  obtain ⟨v,hv⟩ := hx a b he
  rw [cob_X,hv,scalar_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow π hr) _) _

theorem lower_trivial_action [TopologicalSpace R] [IsTopologicalRing R]
    (u : PrimaryTame ⊥ φ τ p q) (hi : IsAdic (principalAdicIdeal π))
    (hx : Lower (π^s) x) (hr : r ≤ s) (hc : Continuous σ)
    (hf : σ φ = X x) (ht : σ τ = Y h 0) (g : G)
    (A : Matrix I I (PrincipalAdicQuotient π r)) :
    (modRep π r σ g).val * A * (modRep π r σ g)⁻¹.val = A := by
  choose z hz using fun a b => Ideal.Quotient.mk_surjective (A a b)
  let U := Matrix.of z
  have he : readM π r U = A := Matrix.ext hz
  have hm := (matrixCobound_integral hc U).mod hi r
  have hzero : IsMatrixCycle (modRep π r σ) 0 := by
    intro a b
    simp only [Pi.zero_apply,mul_zero,zero_mul,add_zero]
  have heq : modCochain π r (matrixCobound σ U) = 0 := by
    apply IsMatrixCycle.ext (dense u) hm.cycle hzero hm.lc
      ((IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Filter.Eventually.of_forall fun _ => rfl)
    rintro (_|_)
    · change readM π r (cob (σ φ) U) = 0
      rw [hf]
      exact lower_cob_zero hx hr U
    · have hY : Y h (0:R) = 1 := Units.ext (by rw [Y_val,zero_smul,add_zero]; rfl)
      change readM π r (U - (σ τ).val * U * (σ τ)⁻¹.val) = 0
      rw [ht,hY,inv_one,Units.val_one,one_mul,mul_one,sub_self,map_zero]
  have hz' : readM π r (cob (σ g) U) = 0 := congrFun heq g
  change (principalAdicMk π r).mapMatrix (cob (σ g) U) = 0 at hz'
  rw [map_cob] at hz'
  rw [← he]
  exact (sub_eq_zero.mp hz').symm

#print axioms lower_trivial_action
end GlobalProof.FF.TameBounds
end
