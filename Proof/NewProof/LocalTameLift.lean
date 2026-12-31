module

public import NewProof.LocalFiniteSplit
public import CommonIntermediateFieldOfTheOriginalLocalCoefficientFields433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integral lifting away from p in §4.1. The finite extension precedes
the choice of complete DVR and of the embedding in its residue field.
The lift reduces in the original matrix coordinates. -/
noncomputable section
namespace NewProof.Local
open Matrix Orbit IsLocalRing Graded LiftingCharZero.CHT

variable {k G ι : Type} [Field k] [Finite k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP k p]
  {P : Subgroup G} [P.Normal]

def AwayLifts (p : ℕ) (A : G →* GL ι k) (E : IntermediateField k (AlgebraicClosure k)) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [∀ n, Finite (trunc (maximalIdeal R) n)] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    (_ : IsAdic (maximalIdeal R)) (t : (ResidueField R)ˣ →* Rˣ)
    (_ : ∀ x, residue R (t x).val = x.val)
    (_ : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2+z = 1)
    (f : E →+* ResidueField R),
    let B := (GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A
    ∃ (U : G →* GL ι R) (χ : G →* Rˣ), Continuous U ∧ IsLocallyConstant χ ∧
      (∀ g, χ g = 1 ∨ χ g = -1) ∧ (p ≠ 2 → χ = 1) ∧
      ∀ g, GeneralLinearGroup.map (residue R) (U g) = B g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (B g)) * χ g

theorem TameData.integral (u : TameData P p) {A : G →* GL ι k} (ha : IsLocallyConstant A) :
    ∃ E : IntermediateField k (AlgebraicClosure k), Finite E ∧ AwayLifts p A E := by
  have hp := u.primeTo (A.comp P.subtype) (ha.comp_continuous continuous_subtype_val)
  obtain ⟨E,hE,n,d,e,hs⟩ := finite_split (A:=A) (P:=P) hp
  refine ⟨E,hE,?_⟩
  intro R _ _ _ _ _ _ _ _ _ _ hi t ht h2 f B
  have hB : IsLocallyConstant B := ha.comp (GeneralLinearGroup.map (f.comp (algebraMap k E)))
  obtain ⟨U,χ,hU,hχ,hsign,hodd,h⟩ := u.lift hi ht h2
    (A:=(reindexMatrixGL e).comp B) (hB.comp (reindexMatrixGL e)) (hs _ f)
  let U' := (reindexMatrixGL e.symm).comp U
  have hc : Continuous (reindexMatrixGL (k:=R) e.symm) := by
    apply Continuous.units_map
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (e j)).comp (continuous_apply (e i))
  refine ⟨U',χ,hc.comp hU,hχ,hsign,hodd,fun g => ⟨?_,?_⟩⟩
  · change GeneralLinearGroup.map (residue R) (reindexMatrixGL e.symm (U g)) = _
    rw [reindexMatrixGL_map,(h g).1]
    apply Units.ext
    ext i j
    change (B g).val (e.symm (e i)) (e.symm (e j)) = (B g).val i j
    rw [e.symm_apply_apply,e.symm_apply_apply]
  · have hdet : GeneralLinearGroup.det (U' g) = GeneralLinearGroup.det (U g) :=
      Units.ext (det_reindex_self e.symm (U g).val)
    have hdet' : GeneralLinearGroup.det (((reindexMatrixGL e).comp B) g) =
        GeneralLinearGroup.det (B g) := Units.ext (det_reindex_self e (B g).val)
    rw [hdet,(h g).2,hdet']

omit [Fact p.Prime] [CharP k p] [Finite k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
theorem AwayLifts.mono {A : G →* GL ι k} {E F : IntermediateField k (AlgebraicClosure k)}
    (h : AwayLifts p A E) (hEF : E ≤ F) : AwayLifts p A F := by
  intro R _ _ _ _ _ _ _ _ _ _ hi t ht h2 f
  exact h R hi t ht h2 (f.comp (IntermediateField.inclusion hEF).toRingHom)

theorem common_away_field {J : Type} [Finite J] (G : J → Type)
    [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
    [∀ j, IsTopologicalGroup (G j)] [∀ j, CompactSpace (G j)]
    [∀ j, TotallyDisconnectedSpace (G j)]
    (P : ∀ j, Subgroup (G j)) [∀ j, (P j).Normal] (u : ∀ j, TameData (P j) p)
    (A : ∀ j, G j →* GL ι k) (ha : ∀ j, IsLocallyConstant (A j))
    (E₀ : IntermediateField k (AlgebraicClosure k)) [Finite E₀] :
    ∃ E : IntermediateField k (AlgebraicClosure k), Finite E ∧ E₀ ≤ E ∧
      ∀ j, AwayLifts p (A j) E := by
  choose K hK using fun j => (u j).integral (ha j)
  let K' : Option J → IntermediateField k (AlgebraicClosure k)
    | none => E₀
    | some j => K j
  let : ∀ a, Finite (K' a) := fun a => match a with
    | none => inferInstanceAs (Finite E₀)
    | some j => (hK j).1
  obtain ⟨E,h,hE,_,_⟩ := oneFiniteOriginalIntermediateFieldContainsAllLocalCoefficientFields433 K'
  exact ⟨E,hE,h none,fun j => (hK j).2.mono (h (some j))⟩

end NewProof.Local
