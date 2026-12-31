module

public import NewProof.AuxTame
public import NewProof.SelmerTameCondition
public import NewProof.SelmerMarking
public import NewProof.SelmerSetup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The unramified centre and its framed local family

The arithmetic norm used here is the norm of the selected prime.
Its valuation constraint supplies the regularity hypotheses of
the tame family theorem at depth independent of that prime.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 9000
set_option maxHeartbeats 450000

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} (A : Setup δ J π i c)
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {I : Subgroup H} {q : ℕ}

/-- The auxiliary prime depth, fixed before N. -/
abbrev tameDepth := AuxTame.depth A.s (2*A.W-1)

theorem tame_center (B : Presentation I p q) (g : SpecialLinearGroup n R)
    (h : (A.s : ℕ∞) < addVal R ((q : R) - algebraMap ℤ_[p] R A.Q₀.val)) :
    ∃ (σ : H →* GL n R) (V : Local.Family π (2*A.W-1) A.tameDepth (Fintype.card n ^ 2 - 1) σ),
      σ B.φ = Mixed.frame (SpecialLinearGroup.toGL g) (A.t (q : ℤ_[p])) ∧
      σ B.τ = 1 ∧ B.P ≤ σ.ker ∧
      (∀ x, GeneralLinearGroup.det (σ x) = 1) ∧
      TameInFrame π A.W i c g V.lattice.Z B.φ B.τ := by
  have wid := A.target.width
  have hw : 0 < 2*A.W-1 := by omega
  have hs := A.target.depth.trans (Nat.sub_le _ _)
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  have hv : (A.s : ℕ∞) < addVal R (algebraMap ℤ_[p] R (q : ℤ_[p]) -
      algebraMap ℤ_[p] R A.Q₀.val) := by rw [map_natCast]; exact h
  obtain ⟨⟨x,diag,det,ratio,gap,_⟩,_⟩ := A.target.regular _ hv
  rw [map_natCast] at ratio
  have : B.P.Normal := B.normal
  obtain ⟨σ,F,φ,τ,member,image⟩ := AuxTame.tame_family B.tame A.target.irred A.adic hp hw hs
    A.target.distinct det ratio gap (Ideal.zero_mem (IsLocalRing.maximalIdeal R))
  have phi : σ B.φ = SpecialLinearGroup.toGL (A.t (q : ℤ_[p])) := by
    rw [φ]
    exact Units.ext diag.symm
  have tau : σ B.τ = 1 := by
    rw [τ]
    apply Units.ext
    rw [AuxTame.Y_val,zero_smul,add_zero]
    rfl
  obtain ⟨prime,d⟩ := member σ F.center
  have im : TameLocal π A.W i c F.lattice.Z B.φ B.τ := (image rfl A.W (by omega)).2
  let U := SpecialLinearGroup.toGL g
  refine ⟨Local.Frame.representation U σ,F.conjugate U,?_,?_,?_,?_,im.conjugate F g⟩
  · change U * σ B.φ * U⁻¹ = _
    rw [phi]
  · change U * σ B.τ * U⁻¹ = _
    rw [tau,mul_one,mul_inv_cancel]
  · intro z hz
    change U * σ z * U⁻¹ = 1
    rw [show σ z = 1 from prime hz,mul_one,mul_inv_cancel]
  · intro z
    change GeneralLinearGroup.det (U * σ z * U⁻¹) = _
    rw [map_mul,map_mul,map_inv,d,mul_one,mul_inv_cancel]

#print axioms tame_center
end NewProof.Selmer.Triples.Setup
