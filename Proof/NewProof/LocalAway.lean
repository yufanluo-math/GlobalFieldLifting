module

public import NewProof.LocalGeneral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The full original-frame lift at a prime away from p after splitting
the prime-to-p inertia constituents. Its determinant discrepancy is an
actual locally constant quadratic character and is trivial for odd p. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded Orbit IsLocalRing LiftingCharZero.CHT

variable {G R ι : Type} [Group G] [TopologicalSpace G] [CommRing R] [IsDomain R]
  [Fintype ι] [DecidableEq ι]

theorem unit_sign {x : Rˣ} (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
  have h : x.val^2 = 1 := congrArg Units.val hx
  exact (sq_eq_one_iff.mp h).imp Units.ext Units.ext

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

omit [IsTopologicalRing R] in
theorem local_sign {χ : G →* Rˣ} (hc : Continuous χ) (hq : ∀ g, χ g ^ 2 = 1) :
    IsLocallyConstant χ := by
  let S : Set Rˣ := {1,-1}
  have hs : S.Finite := Set.finite_insert.mpr (Set.finite_singleton _)
  let : Finite S := hs.to_subtype
  let : DiscreteTopology S := inferInstance
  have h (g : G) : χ g ∈ S := unit_sign (hq g)
  exact ((IsLocallyConstant.iff_continuous _).mpr (hc.subtype_mk h)).comp Subtype.val

variable [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [∀ n, Finite (trunc (maximalIdeal R) n)] [Finite (ResidueField R)]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p] {P : Subgroup G} [P.Normal]
  {t : (ResidueField R)ˣ →* Rˣ}

theorem TameData.lift (u : TameData P p) (hi : IsAdic (maximalIdeal R))
    (ht : ∀ x, residue R (t x).val = x.val)
    (hdyadic : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2+z = 1)
    {A : G →* GL ι (ResidueField R)} (ha : IsLocallyConstant A)
    (hs : OriginalInertiaHasScalarConstituents433 P (matrixGroupLinearHom.comp A)) :
    ∃ (U : G →* GL ι R) (χ : G →* Rˣ), Continuous U ∧ IsLocallyConstant χ ∧
      (∀ g, χ g = 1 ∨ χ g = -1) ∧ (p ≠ 2 → χ = 1) ∧
      ∀ g, GeneralLinearGroup.map (residue R) (U g) = A g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (A g)) * χ g := by
  let V := ι → ResidueField R
  let r := matrixGroupLinearHom.comp A
  let : TopologicalSpace (V ≃ₗ[ResidueField R] V) := ⊥
  let : DiscreteTopology (V ≃ₗ[ResidueField R] V) := ⟨rfl⟩
  let : Finite (V ≃ₗ[ResidueField R] V) :=
    Finite.of_injective (fun e => (e : V → V)) DFunLike.coe_injective
  have hr : IsLocallyConstant r := ha.comp matrixGroupLinearHom
  have hp := u.primeTo (r.comp P.subtype) (hr.comp_continuous continuous_subtype_val)
  obtain ⟨U,χ,hU,hred,hq,hd⟩ := actualLocalTameLiftFromOneNormalizedInertiaKernel433
    P r p hr.continuous hp (Pi.basisFun (ResidueField R) ι) (residue R) residue_surjective
    (fun x h => isUnit_of_map_unit (residue R) x h) t (fun x => Units.ext (ht x)) hs
    (u.constituent ht) (u.multiplicities hi ht (norm_choice_of_primes ht hdyadic))
  have hA (g : G) : GeneralLinearGroup.map (residue R) (U g) = A g :=
    (DFunLike.congr_fun hred g).trans (basisMatrixAut_standard (A g))
  have hd' (g : G) : GeneralLinearGroup.det (U g) = χ g * t (GeneralLinearGroup.det (A g)) := by
    rw [hd]
    exact congrArg (fun X => χ g * t (GeneralLinearGroup.det X)) (basisMatrixAut_standard (A g))
  let d := t.comp (GeneralLinearGroup.det.comp A)
  have he : (fun g => GeneralLinearGroup.det (U g) / d g) = χ :=
    funext fun g => div_eq_iff_eq_mul.mpr (hd' g)
  have hc : Continuous χ := he ▸
    (GeneralLinearGroup.continuous_det.comp hU).div' ((ha.comp GeneralLinearGroup.det).comp t).continuous
  refine ⟨U,χ,hU,local_sign hc hq,fun g => unit_sign (hq g),?_,
    fun g => ⟨hA g,(hd' g).trans (mul_comm _ _)⟩⟩
  intro hodd
  apply MonoidHom.ext
  intro g
  have hde := congrArg (GeneralLinearGroup.det (n:=ι)) (hA g)
  rw [GeneralLinearGroup.map_det,hd',map_mul] at hde
  change reduceUnit R (χ g) * reduceUnit R (t (GeneralLinearGroup.det (A g))) =
    GeneralLinearGroup.det (A g) at hde
  rw [show reduceUnit R (t (GeneralLinearGroup.det (A g))) =
    GeneralLinearGroup.det (A g) from Units.ext (ht _),mul_eq_right] at hde
  rcases unit_sign (hq g) with h|h
  · exact h
  · have hm := congrArg Units.val hde
    rw [h] at hm
    change residue R (-1:R) = 1 at hm
    rw [map_neg,map_one,neg_eq_iff_add_eq_zero,one_add_one_eq_two] at hm
    have h2 : p ∣ 2 := (CharP.cast_eq_zero_iff _ p _).mp (by simpa using hm)
    exact (hodd (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left
      (Fact.out : Nat.Prime p).ne_one)).elim

end NewProof.Local
