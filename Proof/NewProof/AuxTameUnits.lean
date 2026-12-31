module

public import NewProof.AuxTameAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Integrating the horizontal diagonal directions

Work with multiplicative units. One spare diagonal entry corrects
the determinant exactly, and the first two factors remain equal.
For two-dimensional matrices the horizontal diagonal vanishes.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix LiftingAudit IsLocalRing
variable {I R S : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]
    {π : R} {i j : I} {a r : ℕ}

theorem square_zero (π : R) (ha : r ≤ a) :
    principalAdicMk π (a+r) (π^a) * principalAdicMk π (a+r) (π^a) = 0 := by
  rw [← map_mul,← pow_add]
  exact scalar_zero.mpr (pow_dvd_pow _ (by omega : a+r ≤ a+a))

omit [Fintype I] in
theorem prod_linear {t : S} (ht : t*t = 0) (f : I → S) (s : Finset I) :
    (∏ i ∈ s, (1 + t * f i)) = 1 + t * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk,Finset.sum_insert hk,ih]
    have hz : t * f k * (t * ∑ i ∈ s, f i) = 0 := by
      rw [mul_mul_mul_comm,ht,zero_mul]
    rw [add_mul,mul_add (t * f k),one_mul,mul_one,hz,add_zero]
    ring

theorem adjust_units (i : I) (f : R →+* S) (u : I → Rˣ) (hu : (∏ k, f (u k)) = 1) :
    ∃ v : I → Rˣ, (∏ k, v k) = 1 ∧ (∀ k, f (v k) = f (u k)) ∧
      ∀ k, k ≠ i → v k = u k := by
  let t := ∏ k, u k
  let v := fun k => u k * if k = i then t⁻¹ else 1
  have ht : Units.map f.toMonoidHom t = 1 := by
    unfold t
    rw [map_prod]
    apply Units.ext
    change Units.coeHom S (∏ k, Units.map f.toMonoidHom (u k)) = 1
    rw [map_prod]
    exact hu
  refine ⟨v,?_,?_,fun k hk => by simp [v,hk]⟩
  · unfold v
    rw [Finset.prod_mul_distrib]
    simp [t]
  · intro k
    have ht' : f (t⁻¹ : Rˣ).val = 1 := by
      change (Units.map f.toMonoidHom t⁻¹).val = 1
      rw [map_inv,ht,inv_one,Units.val_one]
    by_cases hk : k = i
    · rw [show v k = u k * t⁻¹ by simp [v,hk],Units.val_mul,map_mul,ht',mul_one]
    · simp [v,hk]

theorem scalar_unit [IsLocalRing R] (hπ : π ∈ maximalIdeal R) (ha : 0 < a) (t : R) :
    IsUnit (1 + π^a * t) := by
  apply isUnit_of_map_unit (residue R)
  have hz : residue R π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  rw [map_add,map_one,map_mul,map_pow,hz,zero_pow ha.ne',zero_mul,add_zero]
  exact isUnit_one

theorem diagonal_direction [IsLocalRing R] (hπ : π ∈ maximalIdeal R)
    (h : i ≠ j) (hpos : 0 < a) (hr : r ≤ a)
    {A : Matrix I I R} (ht : A.trace = 0) (ha : alpha i j A = 0) :
    ∃ u : I → Rˣ, (∏ k, u k) = 1 ∧ u i = u j ∧
      ∀ k, principalAdicMk π (a+r) (u k) = principalAdicMk π (a+r) (1 + π^a * A k k) := by
  by_cases hc : Fintype.card I = 2
  · exact ⟨fun _ => 1,by simp,rfl,fun k => by simp [diag_small h hc ht ha k]⟩
  let f := principalAdicMk π (a+r)
  let v (k) := (scalar_unit hπ hpos (A k k)).unit
  have hv (k) : f (v k) = 1 + f (π^a) * f (A k k) := by
    change f (1 + π^a * A k k) = _
    rw [map_add,map_one,map_mul]
  have hp : (∏ k, f (v k)) = 1 := by
    simp_rw [hv]
    rw [prod_linear (square_zero π hr) (fun k => f (A k k)),← map_sum,
      show (∑ k, A k k) = 0 from ht,map_zero,mul_zero,add_zero]
  obtain ⟨l,hli,hlj⟩ := pivot h
  obtain ⟨u,hu,he,hv'⟩ := adjust_units l f v hp
  refine ⟨u,hu,?_,he⟩
  rw [hv' i hli.symm,hv' j (hlj hc).symm]
  have heq : A i i = A j j := by simpa [alpha,hc,sub_eq_zero] using ha
  apply Units.ext
  change 1 + π^a * A i i = 1 + π^a * A j j
  rw [heq]

#print axioms diagonal_direction
end NewProof.AuxTame
