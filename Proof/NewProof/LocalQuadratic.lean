module

public import NewProof.LocalFrobenius
public import NewProof.LocalUnramified
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A new prime of ramification of the dyadic determinant. The reflection
constructed from the spectral projector supplies the quadratic factor. -/
noncomputable section
namespace NewProof.Local
open scoped Classical
open Matrix Graded IsDiscreteValuationRing IsLocalRing
variable {G R ι J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {χ : G →* Rˣ} {H : Subgroup G} {φ : G}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem switch_mul (hne : (-1:Rˣ) ≠ 1) (hsgn : ∀ g, χ g = 1 ∨ χ g = -1)
    {T : GL ι R} (ht : T*T = 1) (g h : G) :
    (if χ (g*h) = 1 then 1 else T) =
      (if χ g = 1 then 1 else T) * (if χ h = 1 then 1 else T) := by
  rw [map_mul]
  rcases hsgn g with hg|hg <;> rcases hsgn h with hh|hh <;> simp [hg,hh,hne,ht]

variable [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalGroup G] in
theorem quadratic_twist (hne : (-1:Rˣ) ≠ 1) (hsgn : ∀ g, χ g = 1 ∨ χ g = -1)
    (hl : IsLocallyConstant χ) {T : GL ι R} (ht : T*T = 1) (hd : GeneralLinearGroup.det T = -1)
    (hr : GeneralLinearGroup.map (residue R) T = 1)
    {P : G →* GL ι R} (hp : Continuous P) (hc : ∀ g, Commute (P g) T) :
    ∃ A : G →* GL ι R, Continuous A ∧ ∀ g,
      A g = P g * (if χ g = 1 then 1 else T) ∧
      GeneralLinearGroup.map (residue R) (A g) = GeneralLinearGroup.map (residue R) (P g) ∧
      GeneralLinearGroup.det (A g) = GeneralLinearGroup.det (P g) * χ g := by
  let Y := fun g => if χ g = 1 then 1 else T
  have hm (g h : G) : P (g*h) * Y (g*h) = P g * Y g * (P h * Y h) := by
    have hy : Y (g*h) = Y g * Y h := switch_mul hne hsgn ht g h
    have hs : Commute (P h) (Y g) := by
      dsimp only [Y]
      split
      · exact Commute.one_right _
      · exact hc h
    rw [map_mul,hy,mul_assoc,mul_assoc,← mul_assoc (P h),hs.eq,mul_assoc]
  let A := MonoidHom.mk' (fun g => P g * Y g) hm
  have hl' : IsLocallyConstant Y := hl.comp (fun u => if u = 1 then 1 else T)
  refine ⟨A,hp.mul hl'.continuous,?_⟩
  intro g
  refine ⟨rfl,?_⟩
  change GeneralLinearGroup.map (residue R) (P g * Y g) = _ ∧
    GeneralLinearGroup.det (P g * Y g) = _
  rw [map_mul,map_mul]
  rcases hsgn g with hg|hg <;> simp [Y,hg,hne,hd,hr]

variable [IsAdicComplete (maximalIdeal R) R]
  [∀ m, Finite (trunc (maximalIdeal R) m)]

theorem Unramified.quadratic (u : Unramified H φ) (hi : IsAdic (maximalIdeal R))
    (t : (ResidueField R)ˣ →* Rˣ)
    {A : G →* GL ι (ResidueField R)} (hl : IsLocallyConstant A) (hu : H ≤ A.ker)
    (hne : (-1:Rˣ) ≠ 1) (hsgn : ∀ g, χ g = 1 ∨ χ g = -1) (hχ : IsLocallyConstant χ)
    {F T : GL ι R} (hF : GeneralLinearGroup.map (residue R) F = A φ)
    (hd : GeneralLinearGroup.det F = t (GeneralLinearGroup.det (A φ)))
    (hr : GeneralLinearGroup.map (residue R) T = 1) (ht : T*T = 1)
    (he : GeneralLinearGroup.det T = -1) (hc : Commute F T) :
    ∃ σ : G →* GL ι R, Continuous σ ∧ ∀ g,
      GeneralLinearGroup.map (residue R) (σ g) = A g ∧
      GeneralLinearGroup.det (σ g) = t (GeneralLinearGroup.det (A g)) * χ g := by
  let d := t.comp (GeneralLinearGroup.det.comp A)
  have hd' : IsLocallyConstant d := (hl.comp GeneralLinearGroup.det).comp t
  have hdu : H ≤ d.ker := by
    intro g hg
    simp [d,MonoidHom.mem_ker.mp (hu hg)]
  obtain ⟨P,hp,hpu,hφ,hg,hpl⟩ := u.integral hi hd' hdu hd hc
  have hpr : (GeneralLinearGroup.map (residue R)).comp P = A := by
    let v := GeneralLinearGroup.map (n:=ι) (res (maximalIdeal R) (show 1 ≤ 1 by decide))
    apply u.unique _ _ ((hpl 1).comp v) hl _ hu
    · rw [MonoidHom.comp_apply,hφ,hF]
    · intro g h
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hpu h),map_one]
  obtain ⟨σ,hσ,hσ'⟩ := quadratic_twist hne hsgn hχ ht he hr hp (fun g => (hg g).2)
  refine ⟨σ,hσ,fun g => ⟨(hσ' g).2.1.trans (DFunLike.congr_fun hpr g),?_⟩⟩
  rw [(hσ' g).2.2,(hg g).1]; rfl

end NewProof.Local
