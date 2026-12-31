module

public import NewProof.SelmerTameCenter
public import NewProof.SelmerSite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A new integral chart from the selected Frobenius alone

The mark and the determinant are checked on the full local group
using the unramified restriction of the fixed seed and equality
on the chosen Frobenius.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 9000
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 55000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]

private theorem rerank {R n H : Type} [CommRing R] [TopologicalSpace R] [Fintype n] [DecidableEq n]
    {π : R} [Group H] [TopologicalSpace H] {σ : H →* GL n R}
    {w d a b : ℕ} (V : Local.Family π w d a σ) (h : a = b) :
    ∃ W : Local.Family π w d b σ, W.lattice.Z = V.lattice.Z := by
  subst b
  exact ⟨V,rfl⟩

theorem chart_at (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind)
    (depth : A.tameDepth ≤ a₀) {v : Place} (hv : v ∉ S₀) (g : Γ) (u : SpecialLinearGroup n R)
    (norm : (A.s : ℕ∞) < addVal R ((B.norm v : R) - algebraMap ℤ_[p] R A.Q₀.val))
    (matrix : F.data.seed.P (g * X.loc v (B.model v hv).φ * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π A.N)
        (Mixed.frame (SpecialLinearGroup.toGL u) (A.t (B.norm v : ℤ_[p]))))
    (label : F.data.seed.d (g * X.loc v (B.model v hv).φ * g⁻¹) = 1) :
    ∃ V : F.Chart kind a₀ v, V.g = g ∧
      TameInFrame π A.W i c u V.family.lattice.Z (B.model v hv).φ (B.model v hv).τ := by
  obtain ⟨σ,V,φ,τ,ker,det,tame⟩ := A.tame_center (B.model v hv) u norm
  obtain ⟨W,eq⟩ := rerank V (b := (kind v).rank (Fintype.card n ^ 2 - 1))
    (by rw [sig.outside _ hv]; rfl)
  have mark (x : L v) : F.data.seed.P (g * X.loc v x * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π A.N) (σ x) := by
    apply (B.model v hv).compare F.data.seed.P F.data.lc (X.loc v) (X.continuous v)
      (F.matrix v hv) g (Local.modRep π A.N σ) (Local.lc_modRep A.adic A.N (W.continuous σ W.center))
    · intro z hz
      change GeneralLinearGroup.map (principalAdicMk π A.N) (σ z) = 1
      rw [show σ z = 1 from ker hz,map_one]
    · change _ = GeneralLinearGroup.map (principalAdicMk π A.N) (σ (B.model v hv).φ)
      rw [φ,matrix]
    · change GeneralLinearGroup.map (principalAdicMk π A.N) (σ (B.model v hv).τ) = 1
      rw [τ,map_one]
  have d (x : L v) : GeneralLinearGroup.det (σ x) = δ (F.data.seed.d (g * X.loc v x * g⁻¹)) := by
    rw [det,(B.model v hv).label F.data.seed.d F.label_lc (X.loc v) (X.continuous v)
      (F.det v hv) g label x,map_one]
  exact ⟨⟨g,σ,A.tameDepth,depth,W,mark,d⟩,rfl,eq.symm ▸ tame⟩

#print axioms chart_at
end NewProof.Selmer.Triples.Setup.FixedSeed
