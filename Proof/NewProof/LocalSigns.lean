module

public import NewProof.LocalTameLift

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integer signs preserve their meaning through every coefficient
extension. The same sign can be used for a global quadratic character. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing Graded

variable {G : Type} [Group G] [TopologicalSpace G]

def signCast (R : Type) [CommRing R] : ℤˣ →* Rˣ := Units.map (Int.castRingHom R).toMonoidHom

variable {R S : Type} [CommRing R] [CommRing S]

theorem signCast_natural (f : R →+* S) (s : ℤˣ) :
    Units.map f.toMonoidHom (signCast R s) = signCast S s := by
  apply Units.ext
  change f (s.val:R) = (s.val:S)
  exact map_intCast f _

@[simp] theorem signCast_neg_one (R : Type) [CommRing R] : signCast R (-1) = -1 := by
  apply Units.ext
  change ((-1:ℤ):R) = (-1:R)
  simp

theorem sign_values (R : Type) [CommRing R] (s : ℤˣ) :
    signCast R s = 1 ∨ signCast R s = -1 := by
  rcases Int.units_eq_one_or s with h|h <;> simp [h]

theorem signCast_injective (R : Type) [CommRing R] [CharZero R] :
    Function.Injective (signCast R) := Units.map_injective Int.cast_injective

theorem integer_sign [CharZero R] {χ : G →* Rˣ} (hχ : IsLocallyConstant χ)
    (hs : ∀ g, χ g = 1 ∨ χ g = -1) :
    ∃ s : G →* ℤˣ, IsLocallyConstant s ∧ (signCast R).comp s = χ ∧ (χ = 1 → s = 1) := by
  classical
  let u := fun x : Rˣ => if x = 1 then (1:ℤˣ) else -1
  have hu (g) : signCast R (u (χ g)) = χ g := by
    by_cases h : χ g = 1
    · simp [u,h]
    rw [show u (χ g) = -1 by exact if_neg h,signCast_neg_one]
    exact ((hs g).resolve_left h).symm
  have hm (g h) : u (χ (g*h)) = u (χ g) * u (χ h) := by
    apply signCast_injective R
    rw [map_mul (signCast R),hu,hu,hu,map_mul]
  let s := MonoidHom.mk' (fun g => u (χ g)) hm
  refine ⟨s,hχ.comp u,DFunLike.ext _ _ hu,fun he => ?_⟩
  apply MonoidHom.ext
  intro g
  change u (χ g) = (1:ℤˣ)
  simp [u,he]

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [∀ n, Finite (trunc (maximalIdeal R) n)] [Finite (ResidueField R)]
  {p : ℕ} [CharP (ResidueField R) p]
  {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]

/-- At any specified target coefficient ring the local sign may first
be read in ℤˣ. This is the form used for global approximation. -/
theorem AwayLifts.integer {A : G →* GL ι k} {E : IntermediateField k (AlgebraicClosure k)}
    (h : AwayLifts p A E) (hi : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val)
    (h2 : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2+z = 1)
    (f : E →+* ResidueField R) :
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A
    ∃ (U : G →* GL ι R) (s : G →* ℤˣ), Continuous U ∧ IsLocallyConstant s ∧
      (p ≠ 2 → s = 1) ∧ ∀ g, GeneralLinearGroup.map (residue R) (U g) = B g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (B g)) * signCast R (s g) := by
  obtain ⟨U,χ,hU,hχ,hs,hodd,hr⟩ := h R hi t ht h2 f
  obtain ⟨s,hc,he,h1⟩ := integer_sign hχ hs
  exact ⟨U,s,hU,hc,fun hp => h1 (hodd hp),fun g =>
    ⟨(hr g).1,by rw [show signCast R (s g) = χ g from DFunLike.congr_fun he g]; exact (hr g).2⟩⟩

end NewProof.Local
