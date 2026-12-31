module

public import GlobalProof.FrobFamily

@[expose] public section


/-!
# The integer c_n and the separation of the chosen eigenvalues

The maximum is taken in the coefficient ring, so ramification is
included. A single bound works for all choices of the norm Q.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open Matrix NewProof.Graded IsDiscreteValuationRing FrobFamily
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def maxGap (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).sup (fun d : ℕ => (addVal R (d:R)).toNat)

variable {R I : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {n d e p s : ℕ} {π : R}

def Separated [Fintype I] (s : ℕ) (x : I → Rˣ) : Prop :=
  ∀ a b, a ≠ b → (s:ℕ∞) ≤ addVal R ((x a:R) - (x b:R)) ∧
    addVal R ((x a:R) - (x b:R)) ≤ (s + maxGap R (Fintype.card I) : ℕ)

theorem maxGap_bound [CharZero R] (hd : 0 < d) (hn : d < n) :
    addVal R (d:R) ≤ maxGap R n := by
  have hnz : addVal R (d:R) ≠ ⊤ := fun h =>
    Nat.cast_ne_zero.mpr hd.ne' (addVal_eq_top_iff.mp h)
  rw [← ENat.natCast_toNat hnz,ENat.natCast_le_natCast]
  exact Finset.le_sup (f:=fun m : ℕ => (addVal R (m:R)).toNat) (Finset.mem_Ico.mpr ⟨hd,hn⟩)

theorem separated [CharZero R] [Fact p.Prime] (hn : 2 ≤ n)
    (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hπ : Irreducible π) (hs : 4*e ≤ s) (hd : e ∣ s) (Q : ℤ_[p])
    (hQ : (s : ℕ∞) < addVal R (f Q - f (baseNorm p s e))) :
    Separated s (entry (n:=n) (imageRoot f Q)) := by
  obtain ⟨_,_,_,_,_,diff,_,_⟩ := lemma_8_1 hn f he hp hπ hs hd Q hQ
  let x : Fin n → Rˣ := entry (imageRoot f Q)
  have h (i j : Fin n) (hij : i < j) :
      (s:ℕ∞) ≤ addVal R ((x i:R) - (x j:R)) ∧
      addVal R ((x i:R) - (x j:R)) ≤ (s + maxGap R (Fintype.card (Fin n)) : ℕ) := by
    rw [show addVal R ((x i:R) - (x j:R)) = _ from (diff i j hij).2,
      Fintype.card_fin,ENat.natCast_add]
    exact ⟨le_self_add,add_le_add_right (maxGap_bound (by omega) (by omega)) _⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact h i j hlt
  · rw [← neg_sub,(addVal R).map_neg]
    exact h j i hgt

#print axioms maxGap_bound
#print axioms separated
end GlobalProof.FF.TameBounds
end
