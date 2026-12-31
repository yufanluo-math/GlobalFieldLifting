module

public import GlobalProof.FrobFamilyPower

@[expose] public section


/-!
# The diagonal of Lemma 8.1

With indices starting at zero, the exponent is n - 1 - 2i.
Reversal changes each exponent to its negative, and consecutive
exponents differ by two.
-/
noncomputable section
namespace GlobalProof.FF.FrobFamily
open Matrix NewProof.Graded IsDiscreteValuationRing
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
variable {R : Type*} [CommRing R] {n : ℕ}

def exponent (i : Fin n) : ℤ := (n:ℤ) - 1 - 2 * (i.val:ℤ)

def entry (b : Rˣ) (i : Fin n) : Rˣ := b ^ exponent i

theorem determinant (n : ℕ) (b : Rˣ) : (∏ i : Fin n, entry b i) = 1 := by
  have hx (i : Fin n) : entry b i = b ^ (Fin.revPerm i).val * (b ^ i.val)⁻¹ := by
    have he : exponent i = ((Fin.revPerm i).val : ℤ) - (i.val:ℤ) := by
      change (n:ℤ) - 1 - 2 * (i.val:ℤ) = (i.rev.val:ℤ) - (i.val:ℤ)
      rw [Fin.val_rev]
      omega
    rw [entry,he,zpow_sub,zpow_natCast,zpow_natCast]
  simp only [hx,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  rw [Equiv.prod_comp Fin.revPerm (fun i : Fin n => b ^ i.val),mul_inv_cancel]

def diagonalMatrix (n : ℕ) (b : Rˣ) : SpecialLinearGroup (Fin n) R :=
  diagonalSL (entry b) (determinant n b)

theorem ratio {b : Rˣ} {Q : R} (hb : (b:R)^2 = Q)
    {i j : Fin n} (h : i < j) :
    (entry b i:R) = Q^(j.val-i.val) * (entry b j:R) := by
  have he : exponent i = 2 * ((j.val-i.val : ℕ):ℤ) + exponent j := by
    unfold exponent
    omega
  have hx : entry b i = (b^2)^(j.val-i.val) * entry b j := by
    unfold entry
    rw [he,zpow_add,zpow_mul,zpow_natCast]
    norm_num
  rw [hx,Units.val_mul]
  have hs : Units.coeHom R (b^2) = Q := (map_pow (Units.coeHom R) b 2).trans hb
  rw [show ((b^2)^(j.val-i.val):Rˣ).val = Q^(j.val-i.val) from
    (map_pow (Units.coeHom R) (b^2) _).trans (congrArg (· ^ (j.val-i.val)) hs)]

theorem entry_precision {d : R} {a b : Rˣ} (h : d ∣ (a:R)-(b:R)) (i : Fin n) :
    d ∣ (entry a i:R) - (entry b i:R) := by
  let I : Ideal R := Ideal.span {d}
  let r := Ideal.Quotient.mk I
  let u := Units.map r.toMonoidHom
  have he : u a = u b := Units.ext (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h))
  have he' : u (entry a i) = u (entry b i) := by rw [entry,entry,map_zpow,map_zpow,he]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (show r (entry a i:R) = r (entry b i:R)
    from congrArg Units.val he'))

theorem matrix_precision {π : R} {m : ℕ} {a b : Rˣ}
    (h : π^m ∣ (a:R)-(b:R)) :
    Deep (Ideal.span {π}) m ((diagonalMatrix n a).val - (diagonalMatrix n b).val) :=
  diagonal_deep (x:=fun i => (entry a i:R)) (y:=fun i => (entry b i:R))
    (entry_precision h)

theorem matrix_one (n : ℕ) :
    (diagonalMatrix n (1 : Rˣ)).val = 1 := by
  change diagonal (fun i : Fin n => (entry (1:Rˣ) i:R)) = 1
  simp [entry]

variable [IsDomain R] [IsDiscreteValuationRing R]
variable {p e s : ℕ} [Fact p.Prime]

theorem gap (he : 0 < e) (hp : addVal R (p:R) = e) (hs : e < s)
    {b : Rˣ} {Q : R} (hb : (b:R)^2 = Q) (hQ : addVal R (Q-1) = s)
    {i j : Fin n} (h : i < j) :
    addVal R ((entry b i:R) - (entry b j:R)) = s + addVal R ((j.val-i.val:ℕ):R) := by
  have hi : (e : ℕ∞) < addVal R (Q-1) := by rw [hQ]; exact_mod_cast hs
  rw [ratio hb h, ← sub_one_mul,addVal_mul,addVal_eq_zero_of_unit,add_zero,
    power_gap he hp (by omega) hi,hQ]

#print axioms determinant
#print axioms ratio
#print axioms matrix_precision
#print axioms gap
end GlobalProof.FF.FrobFamily
end
