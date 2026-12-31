module

public import NewProof.SelmerSetup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Choosing all support-independent precisions in order

The parameter W is fixed before requesting Section 9 families.
The integer s is then chosen using eventual cyclotomic values
on the joint residual kernel. Only after the depth threshold a₀
is given do we choose N and L.
-/
noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]

/-- Data independent of the height and the initial support of the
approximation. The bounds are for the two actual compact actions. -/
structure Precision (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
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
  target : NormTarget J π W s e i c Q₀ t
  boundT : CompactBound (primal δ J i) π b
  boundD : CompactBound (dual δ J i) π b
  frames : FrameBound π target.distinct B

variable {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n}

namespace Precision
variable (C : Precision δ J π i c)

abbrev width := 2*C.W-1

lemma width_pos : 1 ≤ C.width := by have := C.target.width; unfold width; omega

abbrev cyclotomic (N : ℕ) := max (N+C.e) (max (C.s+1) (3*C.e))

def atHeight (N : ℕ) (h : C.width ≤ N) : Setup δ J π i c where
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

end Precision

def EventualNorm (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)) : Prop :=
  ∃ m : ℕ, ∀ a ≥ m, ∃ u : ℤ_[p]ˣ, (1,1,u) ∈ J ∧ u.val = 1 + (p:ℤ_[p])^a

section
variable {d : ℕ} [Fintype (ResidueField R)]
  [IsTopologicalRing R] [T2Space R] [CharZero R] [CompactSpace R]
  [DiscreteTopology D] [Finite D] [CharP (ResidueField R) p]
  [Algebra.IsAlgebraic ℤ_[p] R]
  {E : Type} [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

theorem choose_precision (δ : D →* Rˣ) (hd : 2 ≤ d)
    (card : d^2 < Fintype.card (ResidueField R))
    (hπ : Irreducible π) (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    {e : ℕ} (positive : 0 < e) (ram : addVal R (p : R) = e)
    (P : Γ →* GL (Fin d) (ResidueField R)) (det : Γ →* D) (u : Γ →* ℤ_[p]ˣ)
    (hP : IsLocallyConstant (P : Γ → GL (Fin d) (ResidueField R)))
    (hdet : Continuous det) (hu : Continuous u)
    (eventual : EventualNorm (P.prod (det.prod u)).range) :
    Nonempty (Precision δ (P.prod (det.prod u)).range π (⟨0,by omega⟩ : Fin d) ⟨1,by omega⟩) := by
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
  obtain ⟨t,ht⟩ := Mixed.matrices_exist (Graded.regular_frobenius hd card
    (algebraMap ℤ_[p] R) positive val hπ ((le_max_left _ _).trans size) div)
  rw [← base'] at ht
  exact ⟨b,B,e,W,s,Q,t,adic,hp,ram,positive,by unfold W; omega,size,div,base',
    ⟨hπ,hic,width,by omega,hQ,ht⟩,bt,bd,f⟩

#print axioms choose_precision
#print axioms Precision.choose_height
end
end NewProof.Selmer.Triples
