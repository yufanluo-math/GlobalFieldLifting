module

public import NewProof.LocalSigns

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Coefficient-independent sign coordinates and local lift data. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing

variable {R S ι G H K : Type} [CommRing R] [IsLocalRing R]
  [CommRing S] [IsLocalRing S] [Fintype ι] [DecidableEq ι] [Group G] [Group H] [Group K]

/-- Finite determinant quotient used in the joint image. -/
def detSource (A : G →* GL ι (ResidueField R)) (χ : G →* ℤˣ) :
    G →* (ResidueField R)ˣ × ℤˣ := (GeneralLinearGroup.det.comp A).prod χ

def detValues (t : (ResidueField R)ˣ →* Rˣ) : (ResidueField R)ˣ × ℤˣ →* Rˣ :=
  (t.comp (MonoidHom.fst _ _)) * ((signCast R).comp (MonoidHom.snd _ _))

def signedDet (A : G →* GL ι (ResidueField R)) (t : (ResidueField R)ˣ →* Rˣ)
    (χ : G →* ℤˣ) := (detValues t).comp (detSource A χ)

@[simp] theorem signedDet_apply (A : G →* GL ι (ResidueField R))
    (t : (ResidueField R)ˣ →* Rˣ) (χ : G →* ℤˣ) (g : G) :
    signedDet A t χ g = t (GeneralLinearGroup.det (A g)) * signCast R (χ g) := rfl

theorem signedDet_reduces {p : ℕ} [CharP (ResidueField R) p]
    (A : G →* GL ι (ResidueField R)) {t : (ResidueField R)ˣ →* Rˣ}
    (ht : ∀ x, residue R (t x).val = x.val)
    {χ : G →* ℤˣ} (hχ : p ≠ 2 → χ = 1) (g : G) :
    reduceUnit R (signedDet A t χ g) = GeneralLinearGroup.det (A g) := by
  rw [signedDet_apply,map_mul,
    show reduceUnit R (t (GeneralLinearGroup.det (A g))) = GeneralLinearGroup.det (A g)
      from Units.ext (ht _),mul_eq_left]
  by_cases he : p = 2
  · subst p
    rcases sign_values R (χ g) with h|h
    · rw [h,map_one]
    rw [h]
    apply Units.ext
    change residue R (-1:R) = 1
    rw [map_neg,map_one,neg_eq_iff_add_eq_zero,one_add_one_eq_two]
    exact_mod_cast CharP.cast_eq_zero (ResidueField R) 2
  · simp [hχ he]

variable [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace R] [TopologicalSpace S]

omit [TopologicalSpace R] in
theorem detSource_locallyConstant {A : G →* GL ι (ResidueField R)}
    (ha : IsLocallyConstant A) {χ : G →* ℤˣ} (hχ : IsLocallyConstant χ) :
    IsLocallyConstant (detSource A χ) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [ha.eventually_eq g,hχ.eventually_eq g] with y he he'
  exact Prod.ext (congrArg GeneralLinearGroup.det he) he'

/-- A local lift on the actual local group, through a chosen restriction map. -/
structure LiftAt (A : G →* GL ι (ResidueField R)) (δ : G →* Rˣ)
    (v : H →* G) (U : H →* GL ι R) : Prop where
  continuous : Continuous U
  red : ∀ g, GeneralLinearGroup.map (residue R) (U g) = A (v g)
  det : ∀ g, GeneralLinearGroup.det (U g) = δ (v g)

variable {A : G →* GL ι (ResidueField R)} {δ : G →* Rˣ} {v : H →* G} {U : H →* GL ι R}

omit [TopologicalSpace G] in
theorem LiftAt.pull (h : LiftAt A δ v U) (e : K →* H) (he : Continuous e) :
    LiftAt A δ (v.comp e) (U.comp e) := ⟨h.continuous.comp he,fun g => h.red (e g),fun g => h.det (e g)⟩

omit [TopologicalSpace G] in
theorem LiftAt.extend (h : LiftAt A δ v U) (f : R →+* S) (hf : Continuous f)
    (j : ResidueField R →+* ResidueField S)
    (he : (residue S).comp f = j.comp (residue R)) :
    LiftAt ((GeneralLinearGroup.map j).comp A) ((Units.map f.toMonoidHom).comp δ) v
      ((GeneralLinearGroup.map f).comp U) := by
  have hc : Continuous (GeneralLinearGroup.map (n:=ι) f) := by
    apply Continuous.units_map
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact hf.comp ((continuous_apply b).comp (continuous_apply a))
  refine ⟨hc.comp h.continuous,fun g => ?_,fun g => ?_⟩
  · rw [MonoidHom.comp_apply,← MonoidHom.comp_apply,← GeneralLinearGroup.map_comp,he,
      GeneralLinearGroup.map_comp,MonoidHom.comp_apply,h.red]; rfl
  · rw [MonoidHom.comp_apply,GeneralLinearGroup.map_det,h.det]; rfl

omit [TopologicalSpace G] [TopologicalSpace R] [TopologicalSpace S] in
theorem signedDet_extend (f : R →+* S) (j : ResidueField R →+* ResidueField S)
    (t : (ResidueField R)ˣ →* Rˣ) (u : (ResidueField S)ˣ →* Sˣ)
    (he : ∀ x, Units.map f.toMonoidHom (t x) = u (Units.map j.toMonoidHom x))
    (χ : G →* ℤˣ) :
    (Units.map f.toMonoidHom).comp (signedDet A t χ) =
      signedDet ((GeneralLinearGroup.map j).comp A) u χ := by
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.comp_apply,signedDet_apply,signedDet_apply,map_mul,
    signCast_natural,he,MonoidHom.comp_apply,GeneralLinearGroup.map_det]
  rfl

end NewProof.Local
