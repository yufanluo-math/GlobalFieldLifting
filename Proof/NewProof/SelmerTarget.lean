module

public import NewProof.SelmerArithmetic
public import NewProof.MixedNorm

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A prescribed target in the common finite image

The chosen frame is an arbitrary integral special linear matrix.
There is no requirement that the frame itself occur in a Galois image.
-/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing Diagonal Mixed

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {N L W s e : ℕ} {i c : n}
  {Q₀ : ℤ_[p]ˣ} {t : ℤ_[p] → SpecialLinearGroup n R}

/-- All support-independent requirements for the target. -/
structure NormTarget (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (W s e : ℕ) (i c : n) (Q₀ : ℤ_[p]ˣ) (t : ℤ_[p] → SpecialLinearGroup n R) : Prop where
  irred : Irreducible π
  distinct : i ≠ c
  width : 2 ≤ W
  depth : 2*W-1 ≤ s-e
  norm : (1,1,Q₀) ∈ J
  regular : RegularMatrices (algebraMap ℤ_[p] R) π s e i c Q₀.val t

namespace NormTarget
variable (T : NormTarget J π W s e i c Q₀ t)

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

#print axioms prescribed
#print axioms primal_one
#print axioms dual_one
#print axioms recognize
end NormTarget
end NewProof.Selmer.Triples
