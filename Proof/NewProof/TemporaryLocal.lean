module

public import NewProof.TemporaryShort
public import NewProof.MixedTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Actual integral targets and the local homomorphisms in the pullback
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Moving
variable {R ι J G P B : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group J] [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
    {π : R} {I : Ideal R} {a m w : ℕ} [IsDomain R]
    {A : J →* GL ι (trunc I m)} {δ : J →* Rˣ} {D : G →* J} (ha : a ≤ m)
    (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)

/-- The matrix at the upper height encodes the prescribed local change.
The determinant statement and continuity at every height are integral. -/
structure Adjusted (U V : X.decomp r →* GL ι R) (v : X.decomp r → T ι I w) : Prop where
  det : ∀ x, GeneralLinearGroup.det (V x) = GeneralLinearGroup.det (U x)
  lc : ∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (V x))
  eq : ∀ x, GeneralLinearGroup.map (proj I (a+w)) (V x) =
    (matrixKernel ι hI hπ hw).inc (v x) * GeneralLinearGroup.map (proj I (a+w)) (U x)

namespace fiber
variable {U V : X.decomp r →* GL ι R} {v : X.decomp r → T ι I w}

omit [IsDomain R] in
theorem to_local (hl : IsLocallyConstant D)
    (hd : ∀ x, GeneralLinearGroup.det (V x) = δ (D x))
    (hc : ∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (V x)))
    (he : ∀ x, GeneralLinearGroup.map (proj I a) (V x) =
      GeneralLinearGroup.map (red I ha) (A (D x))) (w : ℕ) :
    ∃ d : Inertia.LocalLift X (pr A δ ha w) D r, ∀ x,
      mat A δ ha w (d.hom x) = GeneralLinearGroup.map (proj I (a+w)) (V x) := by
  let F := ((GeneralLinearGroup.map (proj I (a+w))).comp V).prod (D.comp (X.decomp r).subtype)
  have hF (x) : F x ∈ fiber A δ ha w :=
    ⟨he x,(GeneralLinearGroup.map_det _ _).trans (congrArg _ (hd x))⟩
  refine ⟨⟨F.codRestrict _ hF,?_,fun _ => rfl⟩,fun _ => rfl⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(hc (a+w)).eventually_eq x,
    (hl.comp_continuous (continuous_subtype_val : Continuous (Subtype.val : X.decomp r → G))).eventually_eq x]
    with y h₁ h₂
  exact ext h₁ h₂

omit [IsDomain R] in
theorem full_local (hl : IsLocallyConstant D)
    (hU : Mixed.LocalLift (X.decomp r) (A.comp D) (δ.comp D) U) (w : ℕ) :
    ∃ d : Inertia.LocalLift X (pr A δ le_rfl w) D r, ∀ x,
      mat A δ le_rfl w (d.hom x) = GeneralLinearGroup.map (proj I (m+w)) (U x) := by
  apply to_local le_rfl hl (fun x => (hU.1 x).2) hU.2
  intro x
  rw [show A (D x) = GeneralLinearGroup.map (proj I m) (U x) from (hU.1 x).1.symm]
  rfl

theorem changed_local (hl : IsLocallyConstant D)
    (hU : Mixed.LocalLift (X.decomp r) (A.comp D) (δ.comp D) U)
    (d : Inertia.LocalLift X (pr A δ le_rfl w) D r)
    (hd : ∀ x, mat A δ le_rfl w (d.hom x) = GeneralLinearGroup.map (proj I (m+w)) (U x))
    (hV : Adjusted hI hπ hw U V v) :
    ∃ d' : Inertia.LocalLift X (pr A δ ha w) D r,
      Changes ha hI hπ hw d d' v ∧ ∀ x,
      mat A δ ha w (d'.hom x) = GeneralLinearGroup.map (proj I (a+w)) (V x) := by
  have he (x) : GeneralLinearGroup.map (proj I a) (V x) =
      GeneralLinearGroup.map (red I ha) (A (D x)) := by
    have hk := gamma_principal ((matrixKernel ι hI hπ hw).mem (v x))
    rw [Mixed.layer_principal I (Nat.le_add_right a w),MonoidHom.mem_ker] at hk
    rw [← Mixed.layer_gl I (Nat.le_add_right a w),hV.eq,map_mul,hk,one_mul,
      show A (D x) = GeneralLinearGroup.map (proj I m) (U x) from (hU.1 x).1.symm]
    rfl
  obtain ⟨d',hd'⟩ := to_local ha hl (fun x => (hV.det x).trans (hU.1 x).2) hV.lc he w
  refine ⟨d',?_,hd'⟩
  intro x
  rw [hd',hV.eq]
  change _ = _ * mat A δ ha w (shorten A δ ha w (d.hom x))
  rw [short_mat,hd]
  rfl

omit [IsDomain R] in
theorem extract_old {d : Inertia.LocalLift X (pr A δ ha w) D r}
    (hd : ∀ x, mat A δ ha w (d.hom x) = GeneralLinearGroup.map (proj I (a+w)) (V x))
    (hdet : ∀ x, GeneralLinearGroup.det (V x) = δ (D x))
    (hc : ∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (V x)))
    {F : G →* fiber A δ ha w}
    (hconj : ∃ k ∈ (pr A δ ha w).ker, ∀ x : X.decomp r, F x = k * d.hom x * k⁻¹) :
    Mixed.OldTarget X r ((mat A δ ha w).comp F) (δ.comp D) a V := by
  obtain ⟨k,hk,he⟩ := hconj
  refine ⟨hdet,hc,_,gamma hk,fun x => ?_⟩
  rw [MonoidHom.comp_apply,he x,map_mul,map_mul,map_inv,hd]

#print axioms changed_local
#print axioms extract_old
end fiber
end NewProof.Temporary
end
