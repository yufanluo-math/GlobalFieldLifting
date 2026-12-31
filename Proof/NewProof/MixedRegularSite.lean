module

public import NewProof.MixedRetention

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The common form of the local representations at all primes introduced
after height h. In the valuation bound, a lower bound is deliberately
retained but no uniform upper bound is required. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

open IsDiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R] [Fact p.Prime]
    {norm : P → ℕ} {q : ℕ} {i j : ι} {hij : i ≠ j} {Q : R}
    {t : ℤ_[p] → SpecialLinearGroup ι R} {F : Criterion X ι R}
    {T : PrimeData X b p q} {σ : X.decomp b →* GL ι R}


def RegularSite (X : Sites G P B) (b : B) (T : PrimeData X b p q)
    (s : ℕ) (hij : i ≠ j) (Q : R) (t : ℤ_[p] → SpecialLinearGroup ι R)
    (σ : X.decomp b →* GL ι R) : Prop :=
  (s : ℕ∞) < addVal R ((q:R)-Q) ∧ T.tame.W ≤ σ.ker ∧
    ∃ (U : GL ι R) (y : R), 1 ≤ addVal R y ∧
      σ (localFrob X b) = frame U (t (q:ℤ_[p])) ∧
      σ (localTame X b) = frame U (SpecialLinearGroup.transvection hij y)

omit [DecidableEq P] in
theorem NewAt.regular (h : NewAt X b T A δ a n s hij Q t) (ha : 1 ≤ a) :
    ∃ σ, LocalLift (X.decomp b) A δ σ ∧ RegularSite X b T s hij Q t σ := by
  obtain ⟨hl,U,C,y,hu,hw,hy,_,hf,ht⟩ := h
  exact ⟨U,hu,hl,hw,C,y,le_trans (by exact_mod_cast ha) hy,hf,ht⟩

omit [DecidableEq P] in
theorem RegularSite.conj (h : RegularSite X b T s hij Q t σ)
    {V : X.decomp b →* GL ι R} {C : GL ι R} (he : ∀ g, V g = C*σ g*C⁻¹) :
    RegularSite X b T s hij Q t V := by
  obtain ⟨hn,hw,U,y,hy,hφ,hτ⟩ := h
  refine ⟨hn,?_,C*U,y,hy,?_,?_⟩
  · intro g hg
    rw [MonoidHom.mem_ker,he,MonoidHom.mem_ker.mp (hw hg),mul_one,mul_inv_cancel]
  · rw [he,hφ,frame,frame,_root_.mul_inv_rev]
    simp only [mul_assoc]
  · rw [he,hτ,frame,frame,_root_.mul_inv_rev]
    simp only [mul_assoc]

def InitialClass (X : Sites G P B) (S : Finset P) (A : G →* GL ι (trunc I h))
    (δ : G →* Rˣ) (mark : ι → B) (z : Rˣ) (F : Criterion X ι R)
    (D : Selection X S A δ mark z F) : Criterion X ι R := fun b V =>
  ∃ (v : S) (e : D.atPrime v = b) (C : GL ι R),
    ∀ g, V g = C * (e ▸ D.rep v : X.decomp b →* GL ι R) g * C⁻¹

/-- Tag each center by what gives its uniform analytic bound in §9.4. -/
def History (X : Sites G P B) (S : Finset P) (A : G →* GL ι (trunc I h))
    (δ : G →* Rˣ) (mark : ι → B) (z : Rˣ) (F : Criterion X ι R)
    (D : Selection X S A δ mark z F)
    (norm : P → ℕ) (s : ℕ) (hij : i ≠ j) (Q : R) (t : ℤ_[p] → SpecialLinearGroup ι R)
    (b : B) (V : X.decomp b →* GL ι R) : Prop :=
  b ∈ Set.range mark ∨ InitialClass X S A δ mark z F D b V ∨
    (X.prime b ∉ S ∧ ∃ T : PrimeData X b p (norm (X.prime b)), RegularSite X b T s hij Q t V)

variable {A₀ : G →* GL ι (trunc I h)} (D : Selection X S A₀ δ mark z F)

omit [DecidableEq P] in
theorem history_stable (norm : P → ℕ) (s : ℕ) (hij : i ≠ j) (Q : R)
    (t : ℤ_[p] → SpecialLinearGroup ι R) :
    Stable X mark (History X S A₀ δ mark z F D norm s hij Q t) := by
  refine ⟨?_,fun i _ => Or.inl ⟨i,rfl⟩⟩
  intro b U V C hu he
  rcases hu with hm | ⟨v,e,Y,hy⟩ | ⟨ho,T,ht⟩
  · exact Or.inl hm
  · refine Or.inr (Or.inl ⟨v,e,C*Y,?_⟩)
    intro g
    rw [he,hy,_root_.mul_inv_rev]
    simp only [mul_assoc]
  · exact Or.inr (Or.inr ⟨ho,T,ht.conj he⟩)

omit [DecidableEq P] in
theorem history_start (norm : P → ℕ) (s : ℕ) (hij : i ≠ j) (Q : R)
    (t : ℤ_[p] → SpecialLinearGroup ι R) :
    Centers X S A₀ δ mark z (History X S A₀ δ mark z F D norm s hij Q t) := by
  intro v hv
  let l : S := ⟨v,hv⟩
  refine ⟨D.atPrime l,D.at_eq l,D.rep l,D.lifts l,D.diag l,Or.inr (Or.inl ⟨l,rfl,1,?_⟩)⟩
  intro g
  simp

#print axioms history_start
#print axioms history_stable
end NewProof.Mixed
end
