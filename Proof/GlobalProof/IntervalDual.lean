module

public import GlobalProof.IntervalPatch

@[expose] public section


/-!
# Duality for the modified local conditions

This is the variant of the number-field stopping argument for eigenvalue
gaps in an interval. The original proof is reused below with the target
hypothesis changed. No condition on the cardinality of the residue field
is used. The correction threshold is evaluated at the upper endpoint.
-/

/- Adapted from NewProof.SelmerSiteCount. -/
-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]

namespace State
variable (s : F.State kind a₀)

/-- The local Tate pairings and the two adjacent cardinality
identities for an actual system of integral families. -/
structure Count where
  finiteT : ∀ j, Finite (s.source.T j).H1
  finiteY : ∀ j, Finite (s.source.Y j).H1
  tate : ∀ j v, Pairing R (s.source.LocalT s.atPlace s.continuous j v).H1
    (s.source.LocalY s.atPlace s.continuous j v).H1 RationalCircle
  adjoint : ∀ j k, 0 < j → j < k → k ≤ 2*A.W-1 → ∀ v x y,
    (tate k v).pair x (((s.source.twisted finiteY).incAt s.atPlace s.continuous j k v).h1 y) =
    (tate j v).pair (((s.source.primal finiteT).redAt s.atPlace s.continuous k j v).h1 x) y
  lower : (s.families.lattices s.continuous finiteT).CardinalFormula
    (s.source.twisted finiteY) tate (A.W-1)
  upper : (s.families.lattices s.continuous finiteT).CardinalFormula
    (s.source.twisted finiteY) tate A.W

def global (sig : Signature S₀ kind) (c : s.Count) :
    s.source.Global s.atPlace s.continuous :=
  s.families.global s.continuous c.finiteT c.finiteY c.tate
    (s.signature sig) c.adjoint c.lower c.upper

def patch (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind) (c : s.Count) :
    A.Patch s.group L where
  S := s.S
  P := s.source
  loc := s.loc
  cont := s.cont
  data := s.global sig c
  frob := s.frobenius B

end State

/-- Standard global duality on every finite support with charts, with
finite Tate tests taken before the condition at any additional prime. -/
structure Cohomology (F : A.FixedSeed X S₀) (a₀ : ℕ) (B : X.Arithmetic S₀ F.data.seed.u)
    (sig : Signature S₀ kind) where
  count : ∀ s : F.State kind a₀, s.Count
  reciprocity : ∀ s : F.State kind a₀, (s.patch B sig (count s)).Reciprocity
  compact : ∀ s : F.State kind a₀, s.families.Duality (s.global sig (count s))

namespace Cohomology
variable {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)

abbrev patch (s : F.State kind a₀) := s.patch B sig (C.count s)

def realization (s : F.State kind a₀) : (C.patch s).Realization a₀ where
  families := s.families
  aligned := rfl
  duality := C.compact s
  reciprocity := C.reciprocity s

end Cohomology
end NewProof.Selmer.Triples.IntervalSetup.FixedSeed
end

/- Adapted from NewProof.SelmerLawCount. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed.State
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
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

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed.State
end

/- Adapted from NewProof.SelmerLawCompact. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed.State
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]

variable [CharP (ResidueField R) p] (s : F.State kind a₀)
  (Laws : Standard.Laws X S₀ F.data.seed.u π) (χ : Primitive π (2*A.W-1))
  {j : ℕ}
open NewProof.Window
open scoped NewProof.Window
variable (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind)

abbrev compactData :=
  (s.tateData Laws χ (Source.Families.fits A)).compact n
    (s.families.window s.continuous).Q (s.families.window s.continuous).hQ
    (matrixEquiv π A.W i)
    (s.source.matrix_action ((Source.Families.fits A).trans A.size))

def compact : s.families.Duality (s.global sig (s.count Laws χ)) where
  pair := (s.compactData Laws χ).pair
  balanced := (s.compactData Laws χ).balanced
  perfect := (s.compactData Laws χ).perfect
  transpose := by
    intro z y
    let C := s.compactData Laws χ
    refine (C.transpose (fun v => ⟨(z v).val,trivial⟩) y).trans ?_
    apply iff_of_eq
    apply congrArg (· = (0 : RationalCircle))
    apply Finset.sum_congr rfl
    intro v _
    change ((s.tateData Laws χ (Source.Families.fits A)).t v).pair
      (s.families.localClass s.continuous v (z v))
      ((s.source.Y A.W).res (s.atPlace v) (s.continuous v) y) =
      (s.pairing Laws χ A.W v).pair (s.families.localClass s.continuous v (z v))
      ((s.source.Y A.W).res (s.atPlace v) (s.continuous v) y)
    rw [s.pairing_eq Laws χ (Source.Families.fits A)]

theorem reciprocity : (s.patch B sig (s.count Laws χ)).Reciprocity := by
  intro x y
  have h := Standard.CompactLaw.reciprocity _ _ _ _ _ _ _ _ (s.compactData Laws χ) x y
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  change (s.pairing Laws χ A.W v).pair
      ((s.source.T A.W).res (s.atPlace v) (s.continuous v) x)
      ((s.source.Y A.W).res (s.atPlace v) (s.continuous v) y) = _
  erw [s.pairing_eq Laws χ (Source.Families.fits A) v]

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed.State
end

/- Adapted from NewProof.SelmerIntegralLocal. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Patch
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {a₀ : ℕ}
  {M : A.Patch G L}

namespace Realization
variable (F : M.Realization a₀)

abbrev Z (v : M.S) := (F.families.lattice v).Z
abbrev reader (v : M.S) := F.families.localReader (fun w => M.cont w) v
abbrev atPlace (v : M.S) := (M.P.T A.W).restrict (M.loc v) (M.cont v)
abbrev cl (v : M.S) (z : F.Z v) := (atPlace v).cl ((F.reader v).reduce z)

lemma cond_iff (v : M.S) (x : (atPlace v).H1) :
    x ∈ M.cond v ↔ ∃ z : F.Z v, F.cl v z = x := by
  have pos : 0 < A.W := by have := A.target.width; omega
  have le := Source.Families.fits A
  change x ∈ (M.data.Z.conditions.allowed A.W v).map (atPlace v).cl ↔ _
  erw [F.aligned,(F.families.lattices _ M.data.finiteT).allowed A.W pos le v]
  change x ∈ (F.families.embed (fun w => M.cont w) A.W v).range.map (atPlace v).cl ↔ _
  erw [F.families.embed_eq _ le v]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := SeedRootPowerLayers.layerProjection_surjective (V := F.Z v) π A.W z
    exact ⟨w,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨SeedRootPowerLayers.layerProjection π A.W z,rfl⟩,rfl⟩

lemma read_matrix (v : M.S) (z : F.Z v) (g : L v) :
    (matrixEquiv π A.W i (((F.reader v).reduce z).val g)).val =
      Local.modCochain π A.W z.val g := by
  change (matrixEquiv π A.W i (SeedRootPowerLayers.layerProjection π A.W
    (integralValue (F.families.lattice v) g z))).val = _
  rw [matrix_mk]
  rfl

end Realization

namespace Enlargement
variable [DecidableEq Place] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : A.Patch H L} {s : M.Selected} (U : Enlargement s N)
  (F : M.Realization a₀) (F' : N.Realization a₀)

lemma old_class (v : M.S) (z : F.Z v) (z' : F'.Z (U.old v))
    (same : z.val = z'.val) : U.traceMap v (F.cl v z) = F'.cl (U.old v) z' := by
  apply congrArg (Realization.atPlace (U.old v)).cl
  apply Subtype.ext
  funext g
  change ((F.reader v).reduce z).val g = ((F'.reader (U.old v)).reduce z').val g
  apply (matrixEquiv π A.W i).injective
  apply Subtype.ext
  erw [F.read_matrix,F'.read_matrix,same]
  rfl

lemma old_image (v : M.S) (same : F.Z v = F'.Z (U.old v)) :
    (M.cond v).map (U.traceMap v) = N.cond (U.old v) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := (F.cond_iff v x).mp hx
    have h : z.val ∈ F'.Z (U.old v) := same ▸ z.property
    exact (F'.cond_iff (U.old v) _).mpr ⟨⟨_,h⟩,(U.old_class F F' v z _ rfl).symm⟩
  · intro h
    obtain ⟨z,rfl⟩ := (F'.cond_iff (U.old v) y).mp h
    have hz : z.val ∈ F.Z v := same.symm ▸ z.property
    let w : F.Z v := ⟨_,hz⟩
    exact ⟨F.cl v w,(F.cond_iff v _).mpr ⟨w,rfl⟩,U.old_class F F' v w z rfl⟩

omit [IsTopologicalGroup G] in
lemma new_image (tame : TameInFrame π A.W i c s.frame (F'.Z U.new) U.φ U.τ) :
    (N.cond U.new).map U.tc =
      atTame (alpha π A.W i c s.frame) (rootLine π A.W A.target.distinct s.frame) := by
  ext p
  obtain ⟨x,y⟩ := p
  erw [← tame.criterion A.target.distinct x y]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨z,rfl⟩ := (F'.cond_iff U.new a).mp ha
    change (((F'.reader U.new).reduce z).val U.φ,((F'.reader U.new).reduce z).val U.τ) = (x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨z.val,z.property,(F'.read_matrix U.new z U.φ).symm,(F'.read_matrix U.new z U.τ).symm⟩
  · rintro ⟨z,hz,hx,hy⟩
    let a : F'.Z U.new := ⟨z,hz⟩
    refine ⟨F'.cl U.new a,(F'.cond_iff U.new _).mpr ⟨a,rfl⟩,?_⟩
    exact Prod.ext
      ((matrixEquiv π A.W i).injective (Subtype.ext ((F'.read_matrix U.new a U.φ).trans hx)))
      ((matrixEquiv π A.W i).injective (Subtype.ext ((F'.read_matrix U.new a U.τ).trans hy)))

end Enlargement
end NewProof.Selmer.Triples.IntervalSetup.Patch
end

/- Adapted from NewProof.SelmerAuxiliary. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Patch.Enlargement
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {a₀ : ℕ}
  {M : A.Patch G L}
  [DecidableEq Place] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : A.Patch H L} {s : M.Selected} (U : Enlargement s N)

/-- The two ordinary facts on local inertia and local Tate duality. -/
structure LocalInput where
  kernel : Subgroup (L s.v)
  prime : Local.ProPrimeTo kernel p
  tame : Local.PrimaryTame kernel U.φ U.τ p (M.frob.norm s.v)
  duality : LocalDuality (N.pairing U.new) U.tc U.dc
    (rootLine π A.W A.target.distinct s.frame) (beta π A.W A.target.distinct s.frame)

omit [DecidableEq Place] [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] in
theorem norm_one (s : M.Selected) : π ^ A.W ∣ (M.frob.norm s.v : R) - 1 := by
  have h := A.target.unit_one (high A)
  have e : principalAdicMk π A.W (algebraMap ℤ_[p] R A.Q₀.val) = principalAdicMk π A.W 1 := by
    rw [map_one]
    exact congrArg Units.val h
  have h₀ : π ^ A.W ∣ algebraMap ℤ_[p] R A.Q₀.val - 1 := by
    have hm := Ideal.Quotient.eq.mp e
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  have hw : A.W ≤ A.L := (high A).trans A.long
  have hd := dvd_add ((pow_dvd_pow π hw).trans s.norm) h₀
  rwa [sub_add_sub_cancel] at hd

variable [CharP (ResidueField R) p]

omit [IsTopologicalGroup G] in
theorem tc_bijective (h : U.LocalInput) : Function.Bijective U.tc := by
  let T := (N.P.T A.W).restrict (N.loc s.v) (N.cont s.v)
  have : Finite T.M := (N.P.primal N.data.finiteT).finite A.W
  exact T.at_tame (U.trivial_T A.W (high A)) U.φ U.τ (Fact.out : p.Prime) A.target.irred
    h.prime h.tame (N.P.t_killed A.W) (norm_one s)

omit [IsTopologicalGroup G] in
theorem dc_bijective (h : U.LocalInput) : Function.Bijective U.dc := by
  let T := (N.P.Y A.W).restrict (N.loc s.v) (N.cont s.v)
  have : Finite T.M := (N.P.twisted N.data.finiteY).finite A.W
  exact T.at_tame (U.trivial_D A.W (high A)) U.φ U.τ (Fact.out : p.Prime) A.target.irred
    h.prime h.tame (N.P.y_killed A.W) (norm_one s)

def added (F' : N.Realization a₀) (h : U.LocalInput)
    (matrix : TameInFrame π A.W i c s.frame (F'.Z U.new) U.φ U.τ) : U.AtAdded where
  tate := h.duality.inCoordinates (U.tc_bijective h) (U.dc_bijective h)
  image := U.new_image F' matrix
  coordinates := LocalDuality.coordinates (U.tc_bijective h) (U.dc_bijective h) _

end NewProof.Selmer.Triples.IntervalSetup.Patch.Enlargement
end

/- Adapted from NewProof.SelmerLarger. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed.Cohomology
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)
  (s : F.State kind a₀) (r : (C.patch s).Selected)
  [CompactSpace Γ]
  (hv : r.v ∉ S₀) (V : F.Chart kind a₀ r.v)
  (eq : X.localMap s.S r.v V.g (B.model r.v hv).φ = r.φ)

def enlarge : Patch.Enlargement r (C.patch (s.insertChart V)) where
  support := rfl
  E := F.expand s.sub (Finset.subset_insert r.v s.S)
  retained := by
    intro v z
    change X.localMap s.S v ((s.insertChart V).frame v) z = X.localMap s.S v (s.frame v) z
    rw [s.old_frame V v.property]
  conjugate := by
    intro z
    exact ⟨_,X.conjugate s.S r.v (s.frame r.v) ((s.insertChart V).frame r.v) z⟩
  φ := (B.model r.v hv).φ
  frob := by
    change X.localMap s.S r.v ((s.insertChart V).frame r.v) (B.model r.v hv).φ = r.φ
    rw [s.new_frame V r.outside,eq]
  τ := (B.model r.v hv).τ
  I := (B.model r.v hv).inQuotient ((s.insertChart V).loc r.v)
    ((s.insertChart V).cont r.v) (X.forget (Finset.subset_insert r.v s.S))
    (Fact.out : p.Prime) (X.kernel_one r.v r.outside ((s.insertChart V).frame r.v))
  tau := rfl

lemma unchanged (v : (C.patch s).S) :
    ((C.patch s).cond v).map ((C.enlarge s r hv V eq).traceMap v) =
      (C.patch (s.insertChart V)).cond ((C.enlarge s r hv V eq).old v) := by
  apply (C.enlarge s r hv V eq).old_image (C.realization s) (C.realization (s.insertChart V)) v
  change (s.chart v v.property).family.lattice.Z =
    ((s.insertChart V).chart v (Finset.mem_insert_of_mem v.property)).family.lattice.Z
  rw [s.old_chart V v.property]

lemma fresh (tame : TameInFrame π A.W i c r.frame V.family.lattice.Z
    (B.model r.v hv).φ (B.model r.v hv).τ) :
    TameInFrame π A.W i c r.frame
      ((C.realization (s.insertChart V)).Z (C.enlarge s r hv V eq).new)
      (C.enlarge s r hv V eq).φ (C.enlarge s r hv V eq).τ := by
  change TameInFrame π A.W i c r.frame
    ((s.insertChart V).chart r.v (Finset.mem_insert_self _ _)).family.lattice.Z
    (B.model r.v hv).φ (B.model r.v hv).τ
  rw [s.new_chart V r.outside]
  exact tame

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed.Cohomology
end

/- Adapted from NewProof.SelmerSiteTate. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed.Cohomology
open Matrix LiftingAudit IsLocalRing Patch.Enlargement
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)

abbrev traceAt (s : F.State kind a₀) (v : Place) := (s.source.T A.W).restrict (s.loc v) (s.cont v)
abbrev dualAt (s : F.State kind a₀) (v : Place) := (s.source.Y A.W).restrict (s.loc v) (s.cont v)

/-- The invariant is used only on cocycles. Its extension to other
functions is immaterial. It can depend on the choice of prolongation. -/
structure Tate where
  inv : ∀ v, Γ → (L v → L v → Coeff π A.W) → RationalCircle
  cup : ∀ (s : F.State kind a₀) (v : s.S),
    CupFormula (T := traceAt s v) (D := dualAt s v) (fun x y => evaluation (V := principalTraceZero n R) π A.W x y)
      (inv v (s.frame v)) ((C.patch s).pairing v)
  perfect : ∀ (s : F.State kind a₀) (v : s.S),
    Function.Injective ((C.patch s).pairing v).pair.flip
  unramified : ∀ (s : F.State kind a₀) (v : s.S), v.val ∉ S₀ →
    UnramifiedCup (T := traceAt s v) (D := dualAt s v) (X.inertia v) ((C.patch s).pairing v)

variable (t : C.Tate) (s : F.State kind a₀) (r : (C.patch s).Selected)
  [CompactSpace Γ]
  (hv : r.v ∉ S₀) (V : F.Chart kind a₀ r.v)
  (eq : X.localMap s.S r.v V.g (B.model r.v hv).φ = r.φ)

include t in
theorem retain : (C.enlarge s r hv V eq).Retains := by
  let U := C.enlarge s r hv V eq
  refine ⟨C.unchanged s r hv V eq,?_⟩
  intro v x y
  have cp : CupFormula (T := traceAt (s.insertChart V) v) (D := dualAt (s.insertChart V) v)
      (fun x y => evaluation (V := principalTraceZero n R) π A.W x y) (t.inv v (s.frame v)) ((C.patch (s.insertChart V)).pairing (U.old v)) := by
    rw [← s.old_frame V v.property]
    exact t.cup (s.insertChart V) (U.old v)
  exact CupFormula.map (t.cup s v) cp
    (U.T.localMap _ _ (s.cont v) ((s.insertChart V).cont v) (U.retained v))
    (U.D'.localMap _ _ (s.cont v) ((s.insertChart V).cont v) (U.retained v))
    (fun _ _ => rfl) x y

variable [CharP (ResidueField R) p]

def newLocal : (C.enlarge s r hv V eq).LocalInput where
  kernel := (B.model r.v hv).P
  prime := (B.model r.v hv).prime
  tame := (B.model r.v hv).tame
  duality := by
    let s' := s.insertChart V
    let U := C.enlarge s r hv V eq
    have : Finite (traceAt s' r.v).M := (s'.source.primal (C.count s').finiteT).finite A.W
    have : Finite (dualAt s' r.v).M := (s'.source.twisted (C.count s').finiteY).finite A.W
    exact (B.model r.v hv).local_duality (T := traceAt s' r.v) (D := dualAt s' r.v)
      (Fact.out : p.Prime) A.target.irred (norm_one r) (rootPair π A.W A.target.distinct r.frame)
      (t.cup s' U.new) (root_adjoint π A.W A.target.distinct r.frame)
      (U.trivial_T A.W (high A)) (U.trivial_D A.W (high A))
      (s'.source.t_killed A.W) (s'.source.y_killed A.W)
      (t.perfect s' U.new) (t.unramified s' U.new hv)

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed.Cohomology
end

/- Adapted from NewProof.SelmerLawTate. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]

variable [CharP (ResidueField R) p] 
  (Laws : Standard.Laws X S₀ F.data.seed.u π) (χ : Primitive π (2*A.W-1))
  {j : ℕ}
variable (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind)

def cohomology : F.Cohomology a₀ B sig where
  count s := s.count Laws χ
  reciprocity s := s.reciprocity Laws χ B sig
  compact s := s.compact Laws χ sig

theorem from_laws (Laws : Standard.Laws X S₀ F.data.seed.u π) :
    ∃ C : F.Cohomology a₀ B sig, Nonempty C.Tate := by
  obtain ⟨θ⟩ := Primitive.exists_of_pos F.data.seed.irred
    (show 0 < 2*A.W-1 by have := A.target.width; omega)
  let C : F.Cohomology a₀ B sig := cohomology Laws θ B sig
  refine ⟨C,⟨⟨fun v g z => Laws.inv v g (fun a b => θ.lower A.W (z a b)),?_,?_,?_⟩⟩⟩
  · intro s v x y
    exact s.cup Laws θ (Source.Families.fits A) v x y
  · intro s v
    change Function.Injective (s.pairing Laws θ A.W v).pair.flip
    rw [s.pairing_eq Laws θ (Source.Families.fits A)]
    exact (s.tateData Laws θ (Source.Families.fits A)).perfect v
  · intro s v hv
    change UnramifiedCup (T := s.source.LocalT s.atPlace s.continuous A.W v)
      (D := s.source.LocalY s.atPlace s.continuous A.W v)
      (X.inertia v) (s.pairing Laws θ A.W v)
    rw [s.pairing_eq Laws θ (Source.Families.fits A)]
    exact Laws.unramified s.S s.sub s.frame s.source.seed.u rfl
      (s.source.T A.W) (s.source.Y A.W) A.W (s.source.coefficient θ (Source.Families.fits A)) v hv

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed
end
