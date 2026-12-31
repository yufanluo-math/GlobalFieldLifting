module

public import GlobalProof.IntervalTarget

@[expose] public section


/-!
# The finite evaluation modules and the choice of an auxiliary prime

This is the variant of the number-field stopping argument for eigenvalue
gaps in an interval. The original proof is reused below with the target
hypothesis changed. No condition on the cardinality of the residue field
is used. The correction threshold is evaluated at the upper endpoint.
-/

/- Adapted from NewProof.SelmerEvaluationAction. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 50000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D] [IsTopologicalRing R] [DiscreteTopology D]
  {δ : D →* Rˣ} {π : R} {i c : n}
  {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G] (P : A.Source G) {j : ℕ}

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma triple (g : G) :
    ∃ a : ↥(group δ J), P.q g = right δ J π A.N A.L a ∧ cyc δ J a = P.seed.u g := by
  obtain ⟨a,h₁,h₂⟩ := P.seed.lifts i g
  refine ⟨a,Subtype.ext (Prod.ext h₁.symm ?_),congrArg Prod.snd h₂⟩
  change (P.seed.d g,readUnit p π A.L (P.seed.u g)) =
    (a.val.2.1,readUnit p π A.L a.val.2.2)
  rw [h₂]

lemma adjoint_triple (hj : j ≤ 2*A.W-1) {g : G} {a : ↥(group δ J)}
    (e : P.q g = right δ J π A.N A.L a) (x : principalTraceZero n R) :
    (P.T j).act g (layerProjection π j x) =
      layerProjection π j (traceZeroConjugation (mat δ J a) x) := by
  let E := integralTraceZeroCoordinateEquiv (R := R) i
  change vectorAction (latticeEquiv E π j) (A.adj.matrix j) (P.q g) _ = _
  rw [e,matrix_layer E _ _ (primal δ J i a) (A.adj.read j hj a)]
  change layerProjection π j (E.symm ((integralTraceZeroMatrixAction i (mat δ J a)).val *ᵥ E x)) = _
  rw [integralTraceZeroMatrixAction_mulVec,E.symm_apply_apply]

lemma cartier_triple (hj : j ≤ 2*A.W-1) {g : G} {a : ↥(group δ J)}
    (e : P.q g = right δ J π A.N A.L a) (y : DualLattice n R) :
    (P.Y j).act g (layerProjection π j y) =
      layerProjection π j (dualEquiv i ((dual δ J i a).val *ᵥ (dualEquiv i).symm y)) := by
  let E := (dualEquiv (R := R) i).symm
  change vectorAction (latticeEquiv E π j) (A.car.matrix j) (P.q g) _ = _
  rw [e,matrix_layer E _ _ (dual δ J i a) (A.car.read j hj a)]
  rfl

theorem evaluation_action (hj : j ≤ 2*A.W-1) (g : G) (x : (P.T j).M) (y : (P.Y j).M) :
    evaluation π j ((P.T j).act g x) ((P.Y j).act g y) =
      algebraMap ℤ_[p] R (P.seed.u g).val • evaluation π j x y := by
  obtain ⟨a,e,u⟩ := P.triple g
  obtain ⟨x,rfl⟩ := layerProjection_surjective (V := principalTraceZero n R) π j x
  obtain ⟨y,rfl⟩ := layerProjection_surjective (V := DualLattice n R) π j y
  rw [P.adjoint_triple hj e,P.cartier_triple hj e,evaluation_mk,evaluation_mk,dual_apply,
    (dualEquiv i).apply_symm_apply,u]
  have hinv : traceZeroConjugation (mat δ J a)⁻¹ (traceZeroConjugation (mat δ J a) x) = x :=
    (traceZeroConjugation (mat δ J a)).symm_apply_apply x
  rw [hinv,map_mul]
  rfl

end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerSourceSystem. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 7000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  [Finite (ResidueField R)] (P : A.Source G)

omit [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_free (i : n) : Module.Free R (principalTraceZero n R) :=
  Module.Free.of_equiv (integralTraceZeroCoordinateEquiv i).symm

omit [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_finite (i : n) : Module.Finite R (principalTraceZero n R) :=
  Module.Finite.of_surjective _ (integralTraceZeroCoordinateEquiv i).symm.surjective

omit [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_rank (i : n) : Module.finrank R (principalTraceZero n R) = Fintype.card n ^ 2 - 1 := by
  rw [(integralTraceZeroCoordinateEquiv i).finrank_eq,Module.finrank_pi]
  change Fintype.card {x : n × n // ¬ x = (i,i)} = _
  rw [Fintype.card_subtype_compl (fun x : n × n => x = (i,i)), Fintype.card_subtype_eq,
    Fintype.card_prod, sq]

omit [Finite (ResidueField R)] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_len (i : n) (hπ : Irreducible π) (j : ℕ) :
    len R (TLayer n R π j) = j * (Fintype.card n ^ 2 - 1) := by
  have : Module.Free R (principalTraceZero n R) := trace_free i
  have : Module.Finite R (principalTraceZero n R) := trace_finite i
  rw [len_free_layer (principalTraceZero n R) hπ,trace_rank i]

omit [TopologicalSpace R] [IsTopologicalRing R] in
lemma finite_small (hπ : Irreducible π) : Finite (R ⧸ Ideal.span {π}) := by
  rw [← hπ.maximalIdeal_eq]
  exact inferInstanceAs (Finite (ResidueField R))

def primal (fin : ∀ j, Finite (P.T j).H1) : System G π A.W := by
  have : Module.Free R (principalTraceZero n R) := trace_free i
  have : Module.Finite R (principalTraceZero n R) := trace_finite i
  have := finite_small A.target.irred
  exact A.adj.system (integralTraceZeroCoordinateEquiv i) P.hq A.target.irred.ne_zero fin

def twisted (fin : ∀ j, Finite (P.Y j).H1) : System G π A.W := by
  have : Module.Free R (DualLattice n R) := Module.Free.of_equiv (dualEquiv i)
  have : Module.Finite R (DualLattice n R) := Module.Finite.of_surjective _ (dualEquiv i).surjective
  have := finite_small A.target.irred
  exact A.car.system (dualEquiv i).symm P.hq A.target.irred.ne_zero fin

/-- An equivalence of the underlying finite modules used only for
counting characters in the unramified calculation. -/
def equal_order (i : n) (π : R) (j : ℕ) : DLayer n R π j ≃ TLayer n R π j :=
  ((latticeEquiv (dualEquiv i).symm π j).trans
    (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j).symm).toEquiv

end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerSourceDual. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 50000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D] [IsTopologicalRing R] [DiscreteTopology D]
  {δ : D →* Rˣ} {π : R} {i c : n}
  {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G] (P : A.Source G) {j : ℕ}
variable [Finite (ResidueField R)] [CharP (ResidueField R) p]

omit [CharP (ResidueField R) p] in
lemma finite_trace (j : ℕ) : Finite (P.T j).M := by
  have := finite_coeff P.seed.irred j
  exact Finite.of_injective _ (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j).injective

omit [CharP (ResidueField R) p] in
lemma finite_dual (j : ℕ) : Finite (P.Y j).M := by
  have := finite_coeff P.seed.irred j
  exact Finite.of_injective _ (latticeEquiv (dualEquiv i).symm π j).injective

omit [Finite (ResidueField R)] in
lemma torsion_trace (j : ℕ) (x : (P.T j).M) : p^j • x = 0 :=
  killed_by_residue_power P.seed.irred (layer_killed (V := principalTraceZero n R) π j) x

omit [Finite (ResidueField R)] in
lemma torsion_dual (j : ℕ) (y : (P.Y j).M) : p^j • y = 0 :=
  killed_by_residue_power P.seed.irred (layer_killed (V := DualLattice n R) π j) y

variable (χ : Primitive π (2*A.W-1))

def coefficient (hj : j ≤ 2*A.W-1) : FiniteDual (P.T j) (P.Y j) P.seed.u j where
  finiteT := P.finite_trace j
  finiteD := P.finite_dual j
  torsionT := P.torsion_trace j
  torsionD := P.torsion_dual j
  e := ⟨(χ.pairing (principalTraceZero n R) j).flip,fun r x y => χ.balanced r x y⟩
  perfect := by
    have := finite_coeff P.seed.irred j
    let b := (Pi.basisFun R (Diagonal.Idx i)).map (integralTraceZeroCoordinateEquiv i).symm
    exact χ.perfect b P.seed.irred.ne_zero hj
  twist := by
    intro g x y
    change χ.lower j (evaluation π j ((P.T j).act g x) ((P.Y j).act g y)) =
      cycloRep j (P.seed.u g) • χ.lower j (evaluation π j x y)
    rw [P.evaluation_action hj,cyclo_scalar P.seed.irred,map_nsmul]

lemma coefficient_apply (hj : j ≤ 2*A.W-1) (x : (P.T j).M) (y : (P.Y j).M) :
    (P.coefficient χ hj).e.pair x y = χ.lower j (evaluation π j x y) := rfl

end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerGlobal. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  [Finite (ResidueField R)] (P : A.Source G)
  {V : Type} [Fintype V] {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))

abbrev LocalT (j : ℕ) (v : V) := (P.T j).restrict (loc v) (hloc v)
abbrev LocalY (j : ℕ) (v : V) := (P.Y j).restrict (loc v) (hloc v)

/-- Data at a single support. The two numerical identities are the
product formulas on the displayed Selmer groups at W and W−1. -/
structure Global where
  finiteT : ∀ j, Finite (P.T j).H1
  finiteY : ∀ j, Finite (P.Y j).H1
  Z : (P.primal finiteT).Lattices loc hloc
  free : ∀ v, Module.Free R (Z.base v)
  finite : ∀ v, Module.Finite R (Z.base v)
  kind : V → PlaceKind
  signature : PlaceKind.signature kind
  rank : ∀ v, Module.finrank R (Z.base v) = (kind v).rank (Fintype.card n ^ 2 - 1)
  tate : ∀ j v, Pairing R (P.LocalT loc hloc j v).H1 (P.LocalY loc hloc j v).H1 RationalCircle
  adjoint : ∀ j k, 0 < j → j < k → k ≤ 2*A.W-1 → ∀ v x y,
    (tate k v).pair x (((P.twisted finiteY).incAt loc hloc j k v).h1 y) =
    (tate j v).pair (((P.primal finiteT).redAt loc hloc k j v).h1 x) y
  lower : Z.CardinalFormula (P.twisted finiteY) tate (A.W-1)
  upper : Z.CardinalFormula (P.twisted finiteY) tate A.W

namespace Global
variable {P loc hloc} (M : P.Global loc hloc)

abbrev cond (j : ℕ) (v : V) : Submodule R (P.LocalT loc hloc j v).H1 :=
  M.Z.conditions.image j v

abbrev X (j : ℕ) : Submodule R (P.T j).H1 := M.Z.conditions.primal j

abbrev Y (j : ℕ) : Submodule R (P.Y j).H1 :=
  M.Z.conditions.dual (P.twisted M.finiteY) M.tate j

abbrev κ := PlaceKind.kappa M.kind (Fintype.card n ^ 2 - 1)

theorem balance : len R (layer π (A.W-1) (M.X A.W)) =
    len R (layer π (A.W-1) (M.Y A.W)) + M.κ := by
  have hfree := M.free
  have hfinite := M.finite
  exact M.Z.balance (P.twisted M.finiteY) M.tate A.target.irred M.kind M.signature _
    M.rank M.adjoint (fun j _ _ => trace_len i A.target.irred j)
    M.lower M.upper P.stable.1 P.stable.2

end Global
end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerSourceAdjoint. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 50000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D] [IsTopologicalRing R] [DiscreteTopology D]
  {δ : D →* Rˣ} {π : R} {i c : n}
  {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G] (P : A.Source G) {j : ℕ}
variable [Finite (ResidueField R)] (ft : ∀ j, Finite (P.T j).H1)
  (fd : ∀ j, Finite (P.Y j).H1)
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (cont : ∀ v, Continuous (loc v)) {k : ℕ}

lemma included (v : V) (h : j ≤ k) (t : k ≤ 2*A.W-1) :
    ((P.twisted fd).incAt loc cont j k v).map = incl (V := DualLattice n R) π h :=
  Wide.inclusion_eq (A.car.wide (dualEquiv i).symm P.hq) h t

lemma reduced (v : V) (h : j ≤ k) (t : k ≤ 2*A.W-1) :
    ((P.primal ft).redAt loc cont k j v).map =
      layerReduction (V := principalTraceZero n R) π h :=
  Wide.reduction_eq (A.adj.wide (integralTraceZeroCoordinateEquiv i) P.hq) h t

variable (χ : Primitive π (2*A.W-1))

theorem adjoint_from_cup (v : V) (h : j ≤ k) (t : k ≤ 2*A.W-1)
    (low : Pairing R (P.LocalT loc cont j v).H1 (P.LocalY loc cont j v).H1 RationalCircle)
    (high : Pairing R (P.LocalT loc cont k v).H1 (P.LocalY loc cont k v).H1 RationalCircle)
    (inv : (L v → L v → RationalCircle) → RationalCircle)
    (cl : CupFormula (T := P.LocalT loc cont j v) (D := P.LocalY loc cont j v)
      (fun x y => χ.lower j (evaluation π j x y)) inv low)
    (ch : CupFormula (T := P.LocalT loc cont k v) (D := P.LocalY loc cont k v)
      (fun x y => χ.lower k (evaluation π k x y)) inv high)
    (x : (P.LocalT loc cont k v).H1) (y : (P.LocalY loc cont j v).H1) :
    high.pair x (((P.twisted fd).incAt loc cont j k v).h1 y) =
      low.pair (((P.primal ft).redAt loc cont k j v).h1 x) y := by
  refine CupFormula.adjoint ch cl ((P.primal ft).redAt loc cont k j v)
    ((P.twisted fd).incAt loc cont j k v) id ?_ (fun _ _ => rfl) x y
  intro x y
  rw [P.included fd loc cont v h t,P.reduced ft loc cont v h t]
  exact χ.transpose h t x y

end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerSelect. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 7000

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G Place : Type} [Group G] [TopologicalSpace G] (P : A.Source G)
  {H : Place → Type} [∀ v, Group (H v)] (S : Finset Place) (loc : ∀ v, H v →* G)

/-- The usual unramified facts and the precise Chebotarev input.
A choice of embedding outside S need not have the selected Frobenius.
   Conjugacy in the finite quotient suffices. -/
structure Frobenius where
  norm : Place → ℕ
  atPrime : Place → G → Prop
  cyclotomic : ∀ v ∉ S, ∀ φ, atPrime v φ → (P.seed.u φ).val = (norm v : ℤ_[p])
  unramified : ∀ v ∉ S, ∀ φ, atPrime v φ → ∀ g,
    ∃ w : G, ∃ m : ℤ, P.q (loc v g) = P.q w * P.q φ ^ m * (P.q w)⁻¹
  chebotarev : ∀ (U : Type) [Group U] [Finite U] (f : G →* U),
    IsLocallyConstant (f : G → U) → ∀ g, ∃ v ∉ S, ∃ φ, atPrime v φ ∧ f φ = f g

variable (F : P.Frobenius S loc)
  (X : Submodule R (P.T A.W).H1) (Y : Submodule R (P.Y A.W).H1)

/-- A single prime, frame and Frobenius for both actual images. -/
structure Selection where
  frame : SpecialLinearGroup n R
  v : Place
  outside : v ∉ S
  φ : G
  frob : F.atPrime v φ
  prescribed : P.q φ = A.target.target δ A.N A.L frame
  norm : π^A.L ∣ (F.norm v : R) - algebraMap ℤ_[p] R A.Q₀.val
  adicNorm : (A.s : ℕ∞) < addVal R ((F.norm v : R) - algebraMap ℤ_[p] R A.Q₀.val)
  determinant : P.seed.d φ = 1
  matrix : P.seed.P φ = GeneralLinearGroup.map (principalAdicMk π A.N)
    (Mixed.frame (SpecialLinearGroup.toGL frame) (A.t (F.norm v : ℤ_[p])))
  localT : ∀ j, j ≤ 2*A.W-1 → ∀ g x, (P.T j).act (loc v g) x = x
  localD : ∀ j, j ≤ 2*A.W-1 → ∀ g x, (P.Y j).act (loc v g) x = x
  trivialT : ∀ x, (P.T A.W).act φ x = x
  trivialD : ∀ x, (P.Y A.W).act φ x = x
  u : ℕ
  w : ℕ
  hu : u ≤ A.C
  hw : w ≤ A.C
  imageT : X.map ((alpha π A.W i c frame).comp ((P.T A.W).eval φ trivialT)) = layer π u ⊤
  imageD : Y.map ((beta π A.W A.target.distinct frame).comp ((P.Y A.W).eval φ trivialD)) =
    layer π w ⊤

variable [Finite D] [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem select (x : (P.T A.W).H1) (hx : x ∈ X) (live : π ^ (A.W-1) • x ≠ 0)
    (y : (P.Y A.W).H1) (hy : y ∈ Y) (live' : π ^ (A.W-1) • y ≠ 0) :
    Nonempty (P.Selection S loc F X Y) := by
  have : Finite (Coeff π A.W) := finite_coeff A.target.irred _
  have : Finite ↥(Image δ J π A.N A.L) := finite_image δ J A.target.irred _ _
  have h := A.large
  have w : A.W ≤ 2*A.W-1 := by omega
  have high : A.b+A.B+A.e+1 ≤ A.W := by omega
  obtain ⟨g,v,hv,φ,hφ,eq,hT,hD,u,hu,w',hw,ex,ey⟩ :=
    A.adj.simultaneous A.car A.target.distinct A.target.irred (Fact.out : p.Prime) A.ram high
      A.boundT A.boundD A.frames S F.atPrime F.chebotarev P.hq (P.seed.left_onto i A.L)
      X Y x hx live y hy live' (A.target.target δ A.N A.L)
      (A.target.primal_one w (w.trans A.size)) (A.target.dual_one w (w.trans A.size) (w.trans A.long))
  obtain ⟨norm,valuation,det,matrix⟩ := A.target.recognize P.seed A.sep A.cyclo g φ
    (F.norm v) (F.cyclotomic v hv φ hφ) eq
  refine ⟨g,v,hv,φ,hφ,eq,norm,valuation,det,matrix,?_,?_,hT,hD,u,w',hu,hw,ex,ey⟩
  · intro j hj z a
    apply A.adj.trivial (integralTraceZeroCoordinateEquiv i) (P.q (loc v z))
    obtain ⟨w,m,hm⟩ := F.unramified v hv φ hφ z
    rw [hm,eq,map_mul,map_mul,map_inv,map_zpow]
    have ht : A.adj.matrix j (A.target.target δ A.N A.L g) = 1 :=
      A.target.primal_one hj (hj.trans A.size) g
    rw [ht,_root_.one_zpow,mul_one,mul_inv_cancel]
  · intro j hj z a
    apply A.car.trivial (dualEquiv i).symm (P.q (loc v z))
    obtain ⟨w,m,hm⟩ := F.unramified v hv φ hφ z
    rw [hm,eq,map_mul,map_mul,map_inv,map_zpow]
    have ht : A.car.matrix j (A.target.target δ A.N A.L g) = 1 :=
      A.target.dual_one hj (hj.trans A.size) (hj.trans A.long) g
    rw [ht,_root_.one_zpow,mul_one,mul_inv_cancel]

/-- The stopping test is exactly nonvanishing of the last dual layer. -/
theorem lemma_10_5 [Finite (P.T A.W).H1] [Finite (P.Y A.W).H1] (κ : ℕ)
    (balance : len R (layer π (A.W-1) X) = len R (layer π (A.W-1) Y) + κ)
    (live : layer π (A.W-1) Y ≠ ⊥) : Nonempty (P.Selection S loc F X Y) := by
  have h : ¬ ∀ y ∈ Y, π ^ (A.W-1) • y = 0 := by
    intro stop
    apply live
    apply le_bot_iff.mp
    rintro _ ⟨y,hy,rfl⟩
    exact stop y hy
  obtain ⟨x,hx,hx',y,hy,hy'⟩ := simultaneous_classes π _ κ X Y balance h
  exact P.select S loc F X Y x hx hx' y hy hy'

end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerExpansion. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit IsLocalRing Topology
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {H : Type} [Group H] [TopologicalSpace H] (P : A.Source G) (P' : A.Source H)

/-- The two seed triples agree as functions on the larger group. -/
structure Expansion where
  q : H →* G
  quot : IsQuotientMap (q : H → G)
  matrix : ∀ h, P.seed.P (q h) = P'.seed.P h
  determinant : ∀ h, P.seed.d (q h) = P'.seed.d h
  cyclotomic : ∀ h, P.seed.u (q h) = P'.seed.u h

namespace Expansion
variable {P P'} (M : P.Expansion P')

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma joint (g : H) : P.q (M.q g) = P'.q g := by
  apply Subtype.ext
  change (P.seed.P (M.q g), P.seed.d (M.q g), readUnit p π A.L (P.seed.u (M.q g))) =
    (P'.seed.P g, P'.seed.d g, readUnit p π A.L (P'.seed.u g))
  rw [M.matrix,M.determinant,M.cyclotomic]

def primal (j : ℕ) : Inflation (P.T j) (P'.T j) where
  q := M.q
  quotientMap := M.quot
  coeff := LinearEquiv.refl R (TLayer n R π j)
  equiv g x := by
    change A.adj.act (integralTraceZeroCoordinateEquiv i) j (P.q (M.q g)) x =
      A.adj.act (integralTraceZeroCoordinateEquiv i) j (P'.q g) x
    rw [M.joint]

def dual (j : ℕ) : Inflation (P.Y j) (P'.Y j) where
  q := M.q
  quotientMap := M.quot
  coeff := LinearEquiv.refl R (DLayer n R π j)
  equiv g x := by
    change A.car.act (dualEquiv i).symm j (P.q (M.q g)) x =
      A.car.act (dualEquiv i).symm j (P'.q g) x
    rw [M.joint]

lemma trivial_primal (j : ℕ) (g : H) (triv : ∀ x, (P.T j).act (M.q g) x = x)
    (x : (P'.T j).M) : (P'.T j).act g x = x :=
  (M.primal j).frob_trivial g (g := M.q g) rfl triv x

lemma trivial_dual (j : ℕ) (g : H) (triv : ∀ x, (P.Y j).act (M.q g) x = x)
    (x : (P'.Y j).M) : (P'.Y j).act g x = x :=
  (M.dual j).frob_trivial g (g := M.q g) rfl triv x

end Expansion
end NewProof.Selmer.Triples.IntervalSetup.Source
end

/- Adapted from NewProof.SelmerFixedSeed. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 32000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}

structure FixedSeed (A : IntervalSetup δ J π i c) (X : Places Γ L) (S₀ : Finset Place) where
  data : A.Source Γ
  matrix : X.Supported S₀ data.seed.P
  det : X.Supported S₀ data.seed.d
  cyclo : X.Supported S₀ data.seed.u

namespace FixedSeed
variable (F : A.FixedSeed X S₀) (h : S₀ ⊆ S)

omit [IsTopologicalGroup Γ] [IsTopologicalRing R] in
lemma label_lc : IsLocallyConstant F.data.seed.d :=
  (IsLocallyConstant.of_discrete (id : D → D)).comp_continuous F.data.hd

omit [IsTopologicalGroup Γ] [IsTopologicalRing R] [DiscreteTopology D] in
lemma cyc_closed : IsClosed (F.data.seed.u.ker : Set Γ) :=
  isClosed_singleton.preimage F.data.hu

def onSupport (h : S₀ ⊆ S) : A.Source (X.group S) where
  seed := {
    irred := A.target.irred
    pos := F.data.seed.pos
    P := X.descend S F.data.seed.P (F.data.lc.isClosed_fiber 1)
      (fun v hv => F.matrix v (mt (@h v) hv))
    d := X.descend S F.data.seed.d (F.label_lc.isClosed_fiber 1)
      (fun v hv => F.det v (mt (@h v) hv))
    u := X.descend S F.data.seed.u F.cyc_closed
      (fun v hv => F.cyclo v (mt (@h v) hv))
    det := by
      intro x
      obtain ⟨g,rfl⟩ := (X.quotient S).surjective x
      exact F.data.seed.det g
    joint := by
      apply F.data.seed.joint.trans
      apply SetLike.ext
      intro y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨X.proj S x,rfl⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨g,rfl⟩ := (X.quotient S).surjective x
        exact ⟨g,rfl⟩
    full := by
      intro B hb det
      obtain ⟨g,hg,hd,hu⟩ := F.data.seed.full B hb det
      exact ⟨X.proj S g,hg,hd,hu⟩
  }
  lc := X.descend_lc S F.data.seed.P F.data.lc (fun v hv => F.matrix v (mt (@h v) hv))
  hd := X.descend_cont S F.data.seed.d (F.label_lc.isClosed_fiber 1) F.data.hd
    (fun v hv => F.det v (mt (@h v) hv))
  hu := X.descend_cont S F.data.seed.u F.cyc_closed F.data.hu
    (fun v hv => F.cyclo v (mt (@h v) hv))

omit [IsTopologicalRing R] in
lemma on_matrix (x : Γ) : (F.onSupport h).seed.P (X.proj S x) = F.data.seed.P x := rfl
omit [IsTopologicalRing R] in
lemma on_det (x : Γ) : (F.onSupport h).seed.d (X.proj S x) = F.data.seed.d x := rfl
omit [IsTopologicalRing R] in
lemma on_cyclo (x : Γ) : (F.onSupport h).seed.u (X.proj S x) = F.data.seed.u x := rfl

def expand (sub : S ⊆ T) : (F.onSupport h).Expansion (F.onSupport (h.trans sub)) where
  q := X.forget sub
  quot := X.forget_quotient sub
  matrix := by
    intro x
    obtain ⟨g,rfl⟩ := (X.quotient T).surjective x
    rw [X.forget_proj, F.on_matrix, F.on_matrix]
  determinant := by
    intro x
    obtain ⟨g,rfl⟩ := (X.quotient T).surjective x
    rw [X.forget_proj, F.on_det, F.on_det]
  cyclotomic := by
    intro x
    obtain ⟨g,rfl⟩ := (X.quotient T).surjective x
    rw [X.forget_proj, F.on_cyclo, F.on_cyclo]

end FixedSeed
end NewProof.Selmer.Triples.IntervalSetup
end

/- Adapted from NewProof.SelmerFrobenius. -/
noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {Γ Place : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {S₀ S : Finset Place} {p : ℕ} [Fact p.Prime]

namespace Triples.IntervalSetup.FixedSeed
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {X : Places Γ L} (F : A.FixedSeed X S₀) (B : X.Arithmetic S₀ F.data.seed.u)

abbrev restrictions (X : Places Γ L) (S : Finset Place) (η : Place → Γ) : ∀ v, L v →* X.group S :=
  fun v => X.localMap S v (η v)

def frobenius (h : S₀ ⊆ S) (η : Place → Γ) :
    (F.onSupport h).Frobenius S (restrictions X S η) where
  norm := B.norm
  atPrime v φ := ∃ hv : v ∉ S₀, ∃ g : Γ, X.localMap S v g (B.model v hv).φ = φ
  cyclotomic := by
    rintro v _ _ ⟨hv,g,rfl⟩
    change (F.data.seed.u (g * X.loc v (B.model v hv).φ * g⁻¹)).val = _
    rw [map_mul,map_mul,map_inv,mul_comm (F.data.seed.u g),mul_inv_cancel_right,B.norm_eq]
  unramified := by
    rintro v hv _ ⟨hv₀,g,rfl⟩ z
    let f := (F.onSupport h).q.comp (X.localMap S v g)
    have lc : IsLocallyConstant f := (F.onSupport h).hq.comp_continuous (X.local_cont S v g)
    have kill : X.inertia v ≤ f.ker := by
      intro x hx
      change (F.onSupport h).q (X.localMap S v g x) = 1
      rw [X.local_kill S v hv g x hx,map_one]
    obtain ⟨m,hm⟩ := (B.model v hv₀).powers f lc kill z
    refine ⟨X.proj S (η v * g⁻¹),m,?_⟩
    change (F.onSupport h).q (X.localMap S v (η v) z) = _
    rw [X.conjugate S v g,map_mul,map_mul,map_inv]
    exact congrArg (fun y => _ * y * _) hm
  chebotarev := by
    intro E _ _ f lc x
    obtain ⟨x,rfl⟩ := (X.quotient S).surjective x
    obtain ⟨v,hv,g,eq⟩ := B.chebotarev S h E (f.comp (X.proj S))
      (lc.comp_continuous (X.quotient S).continuous) x
    exact ⟨v,hv,_,⟨mt (@h v) hv,g,rfl⟩,eq⟩

end Triples.IntervalSetup.FixedSeed
end NewProof.Selmer
end

/- Adapted from NewProof.SelmerMatrices. -/
noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxRecDepth 8000
namespace Triples.IntervalSetup.Source
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  (P : A.Source G) {j : ℕ}

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma matrix_at (hj : j ≤ A.N) (g : G) :
    matrixAt δ J π A.N A.L j (P.q g) = Window.red π hj (P.seed.P g) := by
  rw [matrixAt,dif_pos hj]
  rfl

theorem matrix_action (hj : j ≤ A.N) (g : G) (X : (P.T j).M) :
    matrixEquiv π j i ((P.T j).act g X) =
      traceZeroConjugation (Window.red π hj (P.seed.P g)) (matrixEquiv π j i X) := by
  apply (integralTraceZeroCoordinateEquiv i).injective
  erw [matrix_coord,← integralTraceZeroMatrixAction_mulVec,matrix_coord,← P.matrix_at hj g]
  exact vector_apply (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j)
    (primalAt δ J π A.N A.L i j) (P.q g) X

variable {L : Type} [Group L] {σ : L →* GL n R} {loc : L →* G}

theorem at_center (hj : j ≤ A.N)
    (mark : ∀ x, P.seed.P (loc x) = GeneralLinearGroup.map (principalAdicMk π A.N) (σ x))
    (x : L) (X : principalTraceZero n R) :
    (P.T j).act (loc x) (layerProjection π j X) =
      layerProjection π j (traceZeroConjugation (σ x) X) := by
  apply (matrixEquiv π j i).injective
  erw [P.matrix_action hj,mark,matrix_mk,matrix_mk,matrix_conjugates]
  rfl

end Triples.IntervalSetup.Source
end NewProof.Selmer
end

/- Adapted from NewProof.SelmerFamilies. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxRecDepth 8500
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {P : A.Source G} {loc : ∀ v, L v →* G} {a₀ : ℕ}

structure Families (P : A.Source G) (loc : ∀ v, L v →* G) (a₀ : ℕ) where
  center : ∀ v, L v →* GL n R
  depth : V → ℕ
  bound : ∀ v, depth v ≤ a₀
  kind : V → PlaceKind
  localFamily : ∀ v, Local.Family π (2*A.W-1) (depth v) ((kind v).rank (Fintype.card n ^ 2 - 1))
    (center v)
  mark : ∀ v x, P.seed.P (loc v x) = GeneralLinearGroup.map (principalAdicMk π A.N) (center v x)
  det : ∀ v x, GeneralLinearGroup.det (center v x) = δ (P.seed.d (loc v x))

namespace Families
variable (F : P.Families loc a₀) (hloc : ∀ v, Continuous (loc v))

abbrev lattice (v : V) := (F.localFamily v).lattice

def reader (v : V) (j : ℕ) (hj : j ≤ 2*A.W-1) :
    Reader (F.lattice v) j (P.LocalT loc hloc j v) where
  i := i
  adic := A.adic
  coord := LinearEquiv.refl R (TLayer n R π j)
  action := P.at_center (hj.trans A.size) (F.mark v)

/-- The embedding is used only in the width range. -/
def embed (j : ℕ) (v : V) :
    PowerLayer (V := (F.lattice v).Z) π j →ₗ[R] (P.LocalT loc hloc j v).cycles :=
  if h : j ≤ 2*A.W-1 then (F.reader hloc v j h).embed else 0

lemma embed_eq {j : ℕ} (hj : j ≤ 2*A.W-1) (v : V) :
    F.embed hloc j v = (F.reader hloc v j hj).embed := dif_pos hj

lemma value {j : ℕ} (hj : j ≤ 2*A.W-1) (v : V) (z : (F.lattice v).Z) (g : L v) :
    (F.embed hloc j v (layerProjection π j z)).val g =
      layerProjection π j (integralValue (F.lattice v) g z) := by
  rw [F.embed_eq hloc hj]
  rfl

lemma value_matrix {j : ℕ} (hj : j ≤ 2*A.W-1) (v : V) (z : (F.lattice v).Z) (g : L v) :
    (matrixEquiv π j i ((F.embed hloc j v (layerProjection π j z)).val g)).val =
      Local.modCochain π j z.val g := by
  erw [F.value hloc hj,matrix_mk]
  rfl

variable [Finite (ResidueField R)] (fin : ∀ j, Finite (P.T j).H1)

def lattices : (P.primal fin).Lattices loc hloc where
  base v := ModuleCat.of R (F.lattice v).Z
  embed := F.embed hloc
  injective j _ hj v := by
    erw [F.embed_eq hloc hj]
    exact (F.reader hloc v j hj).injective
  cobound j _ hj v := by
    erw [F.embed_eq hloc hj]
    exact (F.reader hloc v j hj).cobound
  include_eq := by
    intro j k _ jk hk v z
    obtain ⟨z,rfl⟩ := layerProjection_surjective (V := (F.lattice v).Z) π j z
    apply Subtype.ext
    funext g
    let B := A.adj.wide (integralTraceZeroCoordinateEquiv i) P.hq
    change (B.inclusion j k).map ((F.embed hloc j v (layerProjection π j z)).val g) =
      (F.embed hloc k v (layerProjection π k (π ^ (k-j) • z))).val g
    erw [B.inclusion_eq jk.le hk,F.value hloc (jk.le.trans hk),F.value hloc hk,incl_mk,map_smul]
  reduce_eq := by
    intro j k _ jk hk v z
    obtain ⟨z,rfl⟩ := layerProjection_surjective (V := (F.lattice v).Z) π k z
    apply Subtype.ext
    funext g
    let B := A.adj.wide (integralTraceZeroCoordinateEquiv i) P.hq
    change (B.reduction k j).map ((F.embed hloc k v (layerProjection π k z)).val g) =
      (F.embed hloc j v (layerProjection π j z)).val g
    erw [B.reduction_eq jk.le hk,F.value hloc hk,F.value hloc (jk.le.trans hk)]
    rfl

variable [Fintype V] (finY : ∀ j, Finite (P.Y j).H1)
  (tate : ∀ j v, Pairing R (P.LocalT loc hloc j v).H1 (P.LocalY loc hloc j v).H1 RationalCircle)

/-- The two Wiles identities and Tate transposition are stated
directly for the integral lattice reductions. -/
def global (signature : PlaceKind.signature F.kind)
    (adj : ∀ j k, 0 < j → j < k → k ≤ 2*A.W-1 → ∀ v x y,
      (tate k v).pair x (((P.twisted finY).incAt loc hloc j k v).h1 y) =
      (tate j v).pair (((P.primal fin).redAt loc hloc k j v).h1 x) y)
    (lo : (F.lattices hloc fin).CardinalFormula (P.twisted finY) tate (A.W-1))
    (hi : (F.lattices hloc fin).CardinalFormula (P.twisted finY) tate A.W) :
    P.Global loc hloc where
  finiteT := fin
  finiteY := finY
  Z := F.lattices hloc fin
  free v := (F.lattice v).free
  finite v := (F.lattice v).finite
  kind := F.kind
  signature := signature
  rank v := (F.lattice v).rank
  tate := tate
  adjoint := adj
  lower := lo
  upper := hi

end Families
end NewProof.Selmer.Triples.IntervalSetup.Source
end
