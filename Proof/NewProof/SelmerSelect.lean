module

public import NewProof.SelmerSetup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Lemma 10.5 at the fixed seed

Chebotarev is used for an arbitrary finite locally constant group
quotient, together with the values of the cyclotomic character and
the unramified decomposition groups in the old finite quotient.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 7000

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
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

#print axioms select
#print axioms lemma_10_5
end NewProof.Selmer.Triples.Setup.Source
