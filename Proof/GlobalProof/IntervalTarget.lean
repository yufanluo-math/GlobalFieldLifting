module

public import GlobalProof.Prop101
public import GlobalProof.FrobFamilyNorm

@[expose] public section


/-!
# Targets and precision without a restriction on the residue cardinality

This is the variant of the number-field stopping argument for eigenvalue
gaps in an interval. The original proof is reused below with the target
hypothesis changed. No condition on the cardinality of the residue field
is used. The correction threshold is evaluated at the upper endpoint.
-/

/- Adapted from NewProof.SelmerTarget. -/
noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing Diagonal Mixed

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {N L W s e : ℕ} {i c : n}
  {Q₀ : ℤ_[p]ˣ} {t : ℤ_[p] → SpecialLinearGroup n R}

/-- All support-independent requirements for the target. -/
structure IntervalTarget (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (W s e : ℕ) (i c : n) (Q₀ : ℤ_[p]ˣ) (t : ℤ_[p] → SpecialLinearGroup n R) : Prop where
  irred : Irreducible π
  distinct : i ≠ c
  width : 2 ≤ W
  depth : 2*W-1 ≤ s-e
  norm : (1,1,Q₀) ∈ J
  regular : GlobalProof.FF.TameBounds.Matrices (algebraMap ℤ_[p] R) π s e i c Q₀.val t

namespace IntervalTarget
variable (T : IntervalTarget J π W s e i c Q₀ t)

abbrev framed (g : SpecialLinearGroup n R) := Mixed.frame (SpecialLinearGroup.toGL g) (t Q₀.val)

include T in
lemma frame_small (g : SpecialLinearGroup n R) :
    GeneralLinearGroup.map (residue R) (framed (t := t) (Q₀ := Q₀) g) = 1 := by
  have := T.width
  have h := (T.regular.base (w := 1) (by have := T.depth; omega) (SpecialLinearGroup.toGL g)).1
  rw [Graded.principal_eq_ker (q := residue R) (by rw [ker_residue,T.irred.maximalIdeal_eq])] at h
  exact h

def prescribed (δ : D →* Rˣ) (g : SpecialLinearGroup n R) : ↥(group δ J) :=
  ⟨(framed (t := t) (Q₀ := Q₀) g,1,Q₀),by
    apply (mem_compactMatrixPullback _ _ _ _).mpr
    refine ⟨?_,?_⟩
    · change (GeneralLinearGroup.map (residue R) (framed (t := t) (Q₀ := Q₀) g),1,Q₀) ∈ J
      rw [T.frame_small]
      exact T.norm
    · change GeneralLinearGroup.det (Mixed.frame _ _) = δ 1
      rw [frame_det,map_one]⟩

abbrev target (δ : D →* Rˣ) (N L : ℕ) (g : SpecialLinearGroup n R) : ↥(Image δ J π N L) :=
  right δ J π N L (T.prescribed δ g)

include T in
lemma unit_one {j : ℕ} (hj : j ≤ 2*W-1) :
    readUnit p π j Q₀ = 1 := by
  let f := algebraMap ℤ_[p] R
  have z : (s : ℕ∞) < IsDiscreteValuationRing.addVal R (f Q₀.val - f Q₀.val) := by
    rw [sub_self,IsDiscreteValuationRing.addVal_zero]
    simp
  obtain ⟨⟨x,_,_,ratio,_,near⟩,_,_⟩ := T.regular Q₀.val z
  let b := principalAdicMk π j
  have one (a : n) : b (x a).val = 1 := by
    rw [← map_one b]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact (pow_dvd_pow π (hj.trans T.depth)).trans (near a)
  have eq := congrArg b ratio
  rw [one,map_mul,one,mul_one] at eq
  exact Units.ext eq.symm

lemma matrix_one {j : ℕ} (hj : j ≤ 2*W-1) (hn : j ≤ N) (g : SpecialLinearGroup n R) :
    matrixAt δ J π N L j (T.target δ N L g) = 1 := by
  rw [target,matrix_read _ _ _ hn]
  exact (T.regular.base (hj.trans T.depth) (SpecialLinearGroup.toGL g)).1

lemma primal_one {j : ℕ} (hj : j ≤ 2*W-1) (hn : j ≤ N) (g : SpecialLinearGroup n R) :
    primalAt δ J π N L i j (T.target δ N L g) = 1 := by
  rw [primalAt,MonoidHom.comp_apply,T.matrix_one hj hn,map_one]

lemma dual_one {j : ℕ} (hj : j ≤ 2*W-1) (hn : j ≤ N) (hl : j ≤ L) (g : SpecialLinearGroup n R) :
    dualAt δ J π N L i j (T.target δ N L g) = 1 := by
  have hu : unitAt δ J π N L j (T.target δ N L g) = 1 := by
    rw [target,unit_read _ _ _ hl]
    exact T.unit_one hj
  change GeneralLinearGroup.scalar _ (unitAt _ _ _ _ _ _ _) *
    action i (matrixAt δ J π N L j (T.target δ N L g)) = 1
  rw [hu,T.matrix_one hj hn,map_one,map_one,mul_one]

/-- Recover all three prescribed readings at a prime, and replace
the diagonal at Q₀ by the one at the actual norm. -/
lemma recognize {G : Type} [Group G] (P : Seed G δ J π N) (sL : s < L) (nL : N+e ≤ L)
    (g : SpecialLinearGroup n R) (φ : G) (q : ℕ)
    (hu : (P.u φ).val = (q : ℤ_[p])) (eq : P.left i L φ = T.target δ N L g) :
    π^L ∣ (q : R) - algebraMap ℤ_[p] R Q₀.val ∧
    (s : ℕ∞) < IsDiscreteValuationRing.addVal R ((q : R) - algebraMap ℤ_[p] R Q₀.val) ∧
    P.d φ = 1 ∧
    P.P φ = GeneralLinearGroup.map (principalAdicMk π N)
      (Mixed.frame (SpecialLinearGroup.toGL g) (t (q : ℤ_[p]))) := by
  have he : (P.P φ, P.d φ, readUnit p π L (P.u φ)) =
      (GeneralLinearGroup.map (principalAdicMk π N) (framed (t := t) (Q₀ := Q₀) g),
        1,readUnit p π L Q₀) := congrArg Subtype.val eq
  have hc : principalAdicMk π L (algebraMap ℤ_[p] R (P.u φ).val) =
      principalAdicMk π L (algebraMap ℤ_[p] R Q₀.val) :=
    congrArg Units.val (congrArg Prod.snd (congrArg Prod.snd he))
  rw [hu,map_natCast] at hc
  have h := Ideal.Quotient.eq.mp hc
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨v,mat,_⟩ := T.regular.replacement T.irred T.distinct
    (SpecialLinearGroup.toGL g) 0 sL nL h
  exact ⟨h,v,congrArg Prod.fst (congrArg Prod.snd he),(congrArg Prod.fst he).trans mat.symm⟩

end IntervalTarget
end NewProof.Selmer.Triples
end

/- Adapted from NewProof.SelmerSetup. -/
noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]

structure IntervalSetup (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (i c : n) where
  b : ℕ
  B : ℕ
  e : ℕ
  W : ℕ
  s : ℕ
  N : ℕ
  L : ℕ
  Q₀ : ℤ_[p]ˣ
  t : ℤ_[p] → SpecialLinearGroup n R
  adic : IsAdic (Ideal.span {π} : Ideal R)
  continuous : Continuous (algebraMap ℤ_[p] R)
  ram : addVal R (p : R) = e
  large : 2*(b+B+e)+1 < W
  size : 2*W-1 ≤ N
  cyclo : N+e ≤ L
  sep : s < L
  target : IntervalTarget J π W s e i c Q₀ t
  boundT : CompactBound (primal δ J i) π b
  boundD : CompactBound (dual δ J i) π b
  frames : FrameBound π target.distinct B

variable {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n}

namespace IntervalSetup
variable (A : IntervalSetup δ J π i c)

abbrev C := A.b+A.B+A.e

lemma length : 2*A.C < A.W := (Nat.lt_add_one _).trans A.large

lemma short : A.b < A.W := by have := A.large; omega

lemma long : 2*A.W-1 ≤ A.L := by have := A.size; have := A.cyclo; omega

variable [IsTopologicalRing R] [DiscreteTopology D]

abbrev adj := primalShared δ J i A.adic A.continuous A.target.width A.size A.L
abbrev car := dualShared δ J i A.adic A.continuous A.target.width A.size A.long

/-- The same approximation on a quotient G of the absolute Galois group. -/
structure Source (A : IntervalSetup δ J π i c) (G : Type) [Group G] [TopologicalSpace G] where
  seed : Seed G δ J π A.N
  lc : IsLocallyConstant (seed.P : G → GL n (Coeff π A.N))
  hd : Continuous seed.d
  hu : Continuous seed.u

namespace Source
variable {A} {G : Type} [Group G] [TopologicalSpace G] (P : A.Source G)

abbrev q := P.seed.left i A.L
lemma hq : IsLocallyConstant (P.q : G → _) :=
  P.seed.left_lc A.adic A.continuous P.lc P.hd P.hu i A.L

abbrev T (j : ℕ) := A.adj.adjoint P.hq j
abbrev Y (j : ℕ) := A.car.cartier P.hq j

theorem stable :
    len R (P.T A.W).H0 = len R (P.T (A.W-1)).H0 ∧
    len R (P.Y A.W).H0 = len R (P.Y (A.W-1)).H0 :=
  ⟨A.adj.stable (integralTraceZeroCoordinateEquiv i) A.boundT A.short P.hq (P.seed.left_onto i A.L),
   A.car.stable (dualEquiv i).symm A.boundD A.short P.hq (P.seed.left_onto i A.L)⟩

lemma t_killed (j : ℕ) (x : (P.T j).M) : π ^ j • x = 0 :=
  layer_killed (V := principalTraceZero n R) π j x

lemma y_killed (j : ℕ) (x : (P.Y j).M) : π ^ j • x = 0 :=
  layer_killed (V := DualLattice n R) π j x

@[instance_reducible] def topAction : Module (Coeff π A.W) (P.Y A.W).H1 :=
  coeffAction π A.W ((P.Y A.W).killed_h1 _ (P.y_killed A.W))

lemma topScalarTower :
    let _ := P.topAction
    IsScalarTower R (Coeff π A.W) (P.Y A.W).H1 :=
  coeffTower π A.W ((P.Y A.W).killed_h1 _ (P.y_killed A.W))

end Source
end IntervalSetup
end NewProof.Selmer.Triples
end

/- Adapted from NewProof.SelmerPrecision. -/
noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]

/-- Data independent of the height and the initial support of the
approximation. The bounds are for the two actual compact actions. -/
structure IntervalPrecision (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (i c : n) where
  b : ℕ
  B : ℕ
  e : ℕ
  W : ℕ
  s : ℕ
  Q₀ : ℤ_[p]ˣ
  t : ℤ_[p] → SpecialLinearGroup n R
  adic : IsAdic (Ideal.span {π} : Ideal R)
  continuous : Continuous (algebraMap ℤ_[p] R)
  ram : addVal R (p : R) = e
  positive : 0 < e
  large : 2*(b+B+e)+1 < W
  size : max (4*e) (2*W-1+e) ≤ s
  multiple : e ∣ s
  base : Q₀.val = 1+(p:ℤ_[p])^(s/e)
  target : IntervalTarget J π W s e i c Q₀ t
  boundT : CompactBound (primal δ J i) π b
  boundD : CompactBound (dual δ J i) π b
  frames : FrameBound π target.distinct B

variable {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n}

namespace IntervalPrecision
variable (C : IntervalPrecision δ J π i c)

abbrev width := 2*C.W-1

lemma width_pos : 1 ≤ C.width := by have := C.target.width; unfold width; omega

abbrev cyclotomic (N : ℕ) := max (N+C.e) (max (C.s+1) (3*C.e))

def atHeight (N : ℕ) (h : C.width ≤ N) : IntervalSetup δ J π i c where
  b := C.b
  B := C.B
  e := C.e
  W := C.W
  s := C.s
  N := N
  L := C.cyclotomic N
  Q₀ := C.Q₀
  t := C.t
  adic := C.adic
  continuous := C.continuous
  ram := C.ram
  large := C.large
  size := h
  cyclo := le_max_left _ _
  sep := by unfold cyclotomic; omega
  target := C.target
  boundT := C.boundT
  boundD := C.boundD
  frames := C.frames

/-- Given a threshold and a lower bound after which the approximation
is available, there is a height meeting all numerical conditions. -/
theorem choose_height (a₀ lower : ℕ) :
    ∃ N ≥ lower, ∃ h : C.width ≤ N,
      max C.width a₀ ≤ N - (C.W-1) ∧
      (C.atHeight N h).L ≥ max (N+C.e) (max (C.s+1) (3*C.e)) := by
  let N := max lower (max C.width a₀ + (C.W-1))
  exact ⟨N,le_max_left _ _,by unfold N; omega,by unfold N; omega,le_rfl⟩

end IntervalPrecision

section
variable {d : ℕ}
  [IsTopologicalRing R] [T2Space R] [CharZero R] [CompactSpace R]
  [DiscreteTopology D] [Finite D] [CharP (ResidueField R) p]
  [Algebra.IsAlgebraic ℤ_[p] R]
  {E : Type} [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

theorem choose_interval_precision (δ : D →* Rˣ) (hd : 2 ≤ d)
    (hπ : Irreducible π) (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    {e : ℕ} (positive : 0 < e) (ram : addVal R (p : R) = e)
    (P : Γ →* GL (Fin d) (ResidueField R)) (det : Γ →* D) (u : Γ →* ℤ_[p]ˣ)
    (hP : IsLocallyConstant (P : Γ → GL (Fin d) (ResidueField R)))
    (hdet : Continuous det) (hu : Continuous u)
    (eventual : EventualNorm (P.prod (det.prod u)).range) :
    Nonempty (IntervalPrecision δ (P.prod (det.prod u)).range π (⟨0,by omega⟩ : Fin d) ⟨1,by omega⟩) := by
  let i : Fin d := ⟨0,by omega⟩
  let c : Fin d := ⟨1,by omega⟩
  have hic : i ≠ c := by simp [i,c]
  obtain ⟨b,bt,bd⟩ := lemma_10_2 δ (P.prod (det.prod u)).range i hπ adic hinj hp hE
    P det u hP hdet hu rfl
  obtain ⟨B,f⟩ := frame_bound hic hπ.ne_zero adic
  let W := 2*(b+B+e)+2
  have width : 2 ≤ W := by unfold W; omega
  let m := max (4*e) (2*W-1+e)
  obtain ⟨k,hk⟩ := eventual
  let r := max k m
  obtain ⟨Q,hQ,base⟩ := hk r (le_max_left _ _)
  let s := r * e
  have size : m ≤ s := (le_max_right _ _).trans (Nat.le_mul_of_pos_right r positive)
  have div : e ∣ s := dvd_mul_left _ _
  have base' : Q.val = 1+(p:ℤ_[p])^(s/e) := by
    rw [base,show s/e = r from Nat.mul_div_cancel r positive]
  have depth := (le_max_right (4*e) (2*W-1+e)).trans size
  have val : addVal R (algebraMap ℤ_[p] R (p : ℤ_[p])) = e := by rwa [map_natCast]
  let t := GlobalProof.FF.FrobFamily.t d (algebraMap ℤ_[p] R)
  have ht := GlobalProof.FF.TameBounds.lemma_8_1_matrices hd
    (algebraMap ℤ_[p] R) positive val hπ ((le_max_left _ _).trans size) div
  unfold GlobalProof.FF.FrobFamily.baseNorm at ht
  rw [← base'] at ht
  exact ⟨b,B,e,W,s,Q,t,adic,hp,ram,positive,by unfold W; omega,size,div,base',
    ⟨hπ,hic,width,by omega,hQ,ht⟩,bt,bd,f⟩

end
end NewProof.Selmer.Triples
end

#print axioms NewProof.Selmer.Triples.choose_interval_precision
