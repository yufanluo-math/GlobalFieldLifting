module

public import NewProof.SelmerLaws
public import NewProof.SelmerSourceAdjoint
public import NewProof.SelmerSiteCount

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The two numerical inputs and adjunction from a single-level law
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed.State
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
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
  [Finite (ResidueField R)] [DecidableEq Place]

variable [CharP (ResidueField R) p] (s : F.State kind a₀)
  (Laws : Standard.Laws X S₀ F.data.seed.u π) (χ : Primitive π (2*A.W-1))
  {j : ℕ}

omit [DecidableEq Place] in
include Laws in
lemma finiteT (j : ℕ) : Finite (s.source.T j).H1 :=
  Laws.finite s.S s.sub _ j (s.source.finite_trace j) (s.source.torsion_trace j)

omit [DecidableEq Place] in
include Laws in
lemma finiteY (j : ℕ) : Finite (s.source.Y j).H1 :=
  Laws.finite s.S s.sub _ j (s.source.finite_dual j) (s.source.torsion_dual j)

abbrev tateData (h : j ≤ 2*A.W-1) :=
  Laws.tate s.S s.sub s.frame s.source.seed.u rfl
    (s.source.T j) (s.source.Y j) j (s.source.coefficient χ h)

def pairing (j : ℕ) (v : s.S) :
    Pairing R (s.source.LocalT s.atPlace s.continuous j v).H1
      (s.source.LocalY s.atPlace s.continuous j v).H1 RationalCircle :=
  if h : j ≤ 2*A.W-1 then (s.tateData Laws χ h).t v else ⟨0,fun _ _ _ => rfl⟩

lemma pairing_eq (h : j ≤ 2*A.W-1) (v : s.S) :
    s.pairing Laws χ j v = (s.tateData Laws χ h).t v := by
  rw [pairing,dif_pos h]

lemma cup (h : j ≤ 2*A.W-1) (v : s.S) :
    CupFormula (T := s.source.LocalT s.atPlace s.continuous j v)
      (D := s.source.LocalY s.atPlace s.continuous j v)
      (fun x y => χ.lower j (evaluation π j x y)) (Laws.inv v (s.frame v))
      (s.pairing Laws χ j v) := by
  rw [s.pairing_eq Laws χ h]
  exact (s.tateData Laws χ h).cup v

lemma formula (h : j ≤ 2*A.W-1) :
    (s.families.lattices s.continuous (s.finiteT Laws)).CardinalFormula
      (s.source.twisted (s.finiteY Laws)) (s.pairing Laws χ) j := by
  have e : Standard.OrderFormula s.atPlace s.continuous (s.source.T j) (s.source.Y j)
      (s.pairing Laws χ j) := by
    rw [show s.pairing Laws χ j = (s.tateData Laws χ h).t from
      funext (s.pairing_eq Laws χ h)]
    exact (s.tateData Laws χ h).orders
  exact e ((s.families.lattices s.continuous (s.finiteT Laws)).conditions.image j)

def count : s.Count where
  finiteT := s.finiteT Laws
  finiteY := s.finiteY Laws
  tate := s.pairing Laws χ
  adjoint j k _ h t v :=
    s.source.adjoint_from_cup (s.finiteT Laws) (s.finiteY Laws) s.atPlace s.continuous
      χ v h.le t _ _ _ (s.cup Laws χ (h.le.trans t) v) (s.cup Laws χ t v)
  lower := s.formula Laws χ (by have := A.target.width; omega)
  upper := s.formula Laws χ (Source.Families.fits A)

#print axioms count
end NewProof.Selmer.Triples.Setup.FixedSeed.State
