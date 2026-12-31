module

public import GlobalProof.FrobFamilyMatrix
public import GlobalProof.FrobFamilyRoot

@[expose] public section


/-!
# Lemma 8.1, the geometric progression in the revised manuscript

The same function t is used at Q and Q₀ and at every L. No assumption
on the size of the residue field is made. The norm condition involving
the cyclotomic image is used in choosing the primes, not in this lemma.
-/
noncomputable section
namespace GlobalProof.FF.FrobFamily
open Matrix NewProof.Graded IsDiscreteValuationRing
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {p e s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R}

def baseNorm (p : ℕ) [Fact p.Prime] (s e : ℕ) : ℤ_[p] := 1 + (p:ℤ_[p])^(s/e)

def t (n : ℕ) (f : ℤ_[p] →+* R) (Q : ℤ_[p]) : SpecialLinearGroup (Fin n) R :=
  diagonalMatrix n (imageRoot f Q)

/-- The specified branch, the geometric progression and both precision
estimates. The formula i < j also gives distinct eigenvalues in
characteristic zero. The indices in Fin n start at 0. -/
theorem lemma_8_1 {n : ℕ} (hn : 2 ≤ n)
    (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hπ : Irreducible π) (hs : 4*e ≤ s) (hd : e ∣ s) (Q : ℤ_[p])
    (hQ : (s : ℕ∞) < addVal R (f Q - f (baseNorm p s e))) :
    let Q₀ := baseNorm p s e
    let b := imageRoot f Q
    let x : Fin n → Rˣ := entry b
    (Root Q₀ (root Q₀) ∧ ∀ a, Root Q₀ a → a = root Q₀) ∧
    (Root Q (root Q) ∧ ∀ a, Root Q a → a = root Q) ∧
    (b:R)^2 = f Q ∧
    (t n f Q).val = diagonal (fun i : Fin n =>
      ((b^((n:ℤ)-1-2*(i.val:ℤ)) : Rˣ):R)) ∧
    (x ⟨0,by omega⟩:R) = f Q * (x ⟨1,by omega⟩:R) ∧
    (∀ i j : Fin n, i < j →
      (x i:R) = f Q ^ (j.val - i.val) * (x j:R) ∧
      addVal R ((x i:R) - (x j:R)) = s + addVal R ((j.val-i.val:ℕ):R)) ∧
    Deep (Ideal.span {π}) (s-e) ((t n f Q).val - 1) ∧
    ∀ L : ℕ, s < L → π^L ∣ f Q - f Q₀ →
      Deep (Ideal.span {π}) (L-e) ((t n f Q).val - (t n f Q₀).val) := by
  let Q₀ := baseNorm p s e
  have h0 : addVal R (f Q₀ - 1) = s := base_norm_gap f hp hd
  have h1 := regular_same_gap hπ (y:=f Q-1) h0
    (by rw [sub_sub_sub_cancel_right]; exact next_dvd hπ hQ)
  have r0 := root_of_gap f he hp (by omega) h0
  have r1 := root_of_gap f he hp (by omega) h1
  have rs := imageRoot_sq f r1.1
  have hpr : addVal R (p:R) = e := by rw [← hp,map_natCast f]
  refine ⟨r0,r1,rs,rfl,?_,?_,?_,?_⟩
  · have a := ratio rs (i:=(⟨0,by omega⟩:Fin n)) (j:=(⟨1,by omega⟩:Fin n))
      (by exact Nat.zero_lt_one)
    simpa only [Nat.sub_zero,pow_one] using a
  · intro i j hij
    exact ⟨ratio rs hij,gap he hpr (by omega) rs h1 hij⟩
  · have h : π^(s-e) ∣ (imageRoot f Q:R) - ((1:Rˣ):R) :=
      root_deep f he hp hπ hs h1 r1.1
    rw [← matrix_one n]
    exact matrix_precision h
  · intro L hsL hL
    exact matrix_precision (root_precision f he hp hπ r0.1 r1.1 (by omega) hL)

#print axioms lemma_8_1
end GlobalProof.FF.FrobFamily
end
