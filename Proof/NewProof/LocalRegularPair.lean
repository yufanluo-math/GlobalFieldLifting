module

public import NewProof.LocalShiftedPrimary
public import NewProof.MixedRegularSite
public import NewProof.AuxTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Uniform regular pairs at the chosen precision. The inertia entry y
is arbitrary in the maximal ideal, including zero. The conjugating
frame can be any integral invertible matrix. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [TopologicalSpace R] [IsTopologicalRing R] {π : R} {i c : n} {w s e : ℕ}
  {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup n R}
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {P : Subgroup H} [P.Normal] {q : ℕ} {φ τ : H}

theorem regular_pair (u : PrimaryTame P φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Mixed.RegularMatrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (h : (s : ℕ∞) < addVal R ((q : R) - algebraMap ℤ_[p] R Q₀))
    (U : GL n R) (y : R) (hy : 1 ≤ addVal R y) :
    ∃ (σ : H →* GL n R),
      Nonempty (Family π w (AuxTame.depth s w) (Fintype.card n ^ 2 - 1) σ) ∧
      σ φ = Mixed.frame U (t (q : ℤ_[p])) ∧
      σ τ = Mixed.frame U (SpecialLinearGroup.transvection hic y) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (σ g) = 1) := by
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  have hv : (s : ℕ∞) < addVal R (algebraMap ℤ_[p] R (q : ℤ_[p]) -
      algebraMap ℤ_[p] R Q₀) := by rw [map_natCast]; exact h
  have hy' : y ∈ IsLocalRing.maximalIdeal R := by
    have hy'' := (Mixed.valuation_mem (a:=1) hπ y).mpr (by simpa using hy)
    rwa [pow_one,← hπ.maximalIdeal_eq] at hy''
  obtain ⟨⟨x,diag,det,ratio,gap,_⟩,deep,_⟩ := reg _ hv
  rw [map_natCast] at ratio
  obtain ⟨ρ,F,hφ,hτ,member,_⟩ := AuxTame.tame_family u hπ hi hp hw
    (hd.trans (Nat.sub_le _ _)) hic det ratio gap hy'
  have phi : ρ φ = SpecialLinearGroup.toGL (t (q : ℤ_[p])) := by
    rw [hφ]
    exact Units.ext diag.symm
  have tau : ρ τ = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hic y) :=
    hτ.trans (Units.ext rfl)
  have hf : GeneralLinearGroup.map (residue R) (ρ φ) = 1 := by
    rw [phi]
    have hf' : SpecialLinearGroup.toGL (t (q : ℤ_[p])) ∈ Graded.principal (Ideal.span {π}) 1 :=
      Graded.mem_principal.mpr (deep.weaken ((show 1 ≤ w from hw).trans hd))
    rw [Graded.principal_eq_ker (q := residue R) (by rw [ker_residue,hπ.maximalIdeal_eq])] at hf'
    exact hf'
  have ht : GeneralLinearGroup.map (residue R) (ρ τ) = 1 := by
    rw [hτ]
    apply Units.ext
    change (residue R).mapMatrix (AuxTame.Y hic y).val = 1
    rw [AuxTame.Y_val,map_add,map_one,AuxTame.map_smul_matrix,
      (residue_eq_zero_iff _).mpr hy',zero_smul,add_zero]
  have hr := u.residual_one hπ hi (F.continuous _ F.center)
    (member ρ F.center).1 hf ht
  refine ⟨Frame.representation U ρ,⟨F.conjugate U⟩,?_,?_,?_⟩
  · change U * ρ φ * U⁻¹ = _
    rw [phi]
  · change U * ρ τ * U⁻¹ = _
    rw [tau]
  · intro g
    change GeneralLinearGroup.map _ (U * ρ g * U⁻¹) = _
    rw [map_mul,map_mul,map_inv,hr,mul_one,mul_inv_cancel]

#print axioms regular_pair
end NewProof.Local
