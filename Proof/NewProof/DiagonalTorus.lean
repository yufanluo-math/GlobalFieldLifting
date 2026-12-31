module

public import NewProof.DiagonalConcrete

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Explicit separating torus and the fixed-class calculation
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix IsLocalRing

variable {n R F : Type*} [DecidableEq n] [Fintype n] [CommRing R] [Field F]
  {r : R →+* F} {t : R} {H : Subgroup (GL n R)} {i j k l : n}

theorem outer_mask (hH : principalSL t ≤ H) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkl : k ≠ l) {u : Rˣ} (hu : t ∣ (u : R)-1) (h12 : (r u.val)^12 ≠ 1) :
    ∃ a : H, ∃ v : n → F, (inclusion H r a).val = diagonal v ∧
      v i / v j = 1 ∧ v k ≠ v l := by
  obtain ⟨a, ha⟩ := pair_in r hH hik u hu
  obtain ⟨b, hb⟩ := pair_in r hH hjk u hu
  let z := r u.val
  let v (m : n) := pair i k z m * pair j k z m
  have hv : (inclusion H r (a*b)).val = diagonal v := by
    rw [map_mul, Units.val_mul, ha, hb, diagonal_mul_diagonal]
  have hi : v i = z := by simp [v, pair, hij, hik]
  have hj : v j = z := by simp [v, pair, hij.symm, hjk]
  have hk : v k = z⁻¹*z⁻¹ := by simp [v, pair, hik.symm, hjk.symm]
  have hn : z ≠ 0 := hi ▸ diag_ne hv i
  have h2 : z^2 ≠ 1 := fun he => h12 (by
    change z^(2*6) = 1
    rw [pow_mul, he, one_pow])
  have h3 : z^3 ≠ 1 := fun he => h12 (by
    change z^(3*4) = 1
    rw [pow_mul, he, one_pow])
  refine ⟨a*b, v, hv, by rw [hi, hj, div_self hn], fun he => ?_⟩
  have hl : v l = z ∨ v l = 1 := by
    by_cases hli : l = i
    · exact Or.inl (hli ▸ hi)
    by_cases hlj : l = j
    · exact Or.inl (hlj ▸ hj)
    exact Or.inr (by simp [v, pair, hli, hlj, hkl.symm])
  rw [hk] at he
  rcases hl with hl|hl
  · rw [hl] at he
    apply h3
    field_simp [hn] at he
    linear_combination -he
  · rw [hl] at he
    apply h2
    field_simp [hn] at he
    linear_combination -he

theorem torus_of_unit (hH : principalSL t ≤ H) {u : Rˣ} (hu : t ∣ (u : R)-1)
    (h12 : (r u.val)^12 ≠ 1) : Torus (inclusion H r) where
  scales i j hij := by
    have hn : r u.val ≠ 0 := (Units.map r.toMonoidHom u).ne_zero
    refine ⟨_, pair_ratio r hH hij u hu, pow_ne_zero _ hn, ?_, ?_, ?_⟩
    · intro he; apply h12
      change (r u.val)^(2*6) = 1
      rw [pow_mul, he, one_pow]
    · intro he; apply h12
      change (r u.val)^(2*(2*3)) = 1
      rw [pow_mul, pow_mul, he, one_pow]
    · intro he; apply h12
      change (r u.val)^(2*(3*2)) = 1
      rw [pow_mul, pow_mul, he, one_pow]
  masks i j hij k l hkl h₁ h₂ := by
    have hh : (i ≠ k ∧ j ≠ k) ∨ (i ≠ l ∧ j ≠ l) := by
      by_cases hik : i = k
      · exact Or.inr ⟨by rw [hik]; exact hkl, fun e => h₁ ⟨hik, e⟩⟩
      by_cases hjk : j = k
      · exact Or.inr ⟨fun e => h₂ ⟨hjk, e⟩, by rw [hjk]; exact hkl⟩
      exact Or.inl ⟨hik, hjk⟩
    rcases hh with ⟨hik, hjk⟩|⟨hil, hjl⟩
    · obtain ⟨a, v, ha, hr, hs⟩ := outer_mask hH hij hik hjk hkl hu h12
      exact ⟨a, v, ha, hr, fun he => hs ((div_eq_one_iff_eq (diag_ne ha l)).mp he)⟩
    · obtain ⟨a, v, ha, hr, hs⟩ := outer_mask hH hij hil hjl hkl.symm hu h12
      exact ⟨a, v, ha, hr, fun he => hs ((div_eq_one_iff_eq (diag_ne ha l)).mp he).symm⟩

variable [Infinite R] [IsLocalRing R]

def lattice (hr : Function.Injective r) (ht : t ∈ maximalIdeal R) (ht0 : r t ≠ 0)
    (hH : principalSL t ≤ H) : RootLattice (inclusion H r) r t where
  inj := inclusion_inj H hr
  ring_inj := hr
  nz := ht0
  torus := by
    obtain ⟨u, hu, h12⟩ := separating_unit hr ht ht0
    exact torus_of_unit hH hu h12
  u := root hH
  mat i j hij x := map_root hH hij x
  squares i j hij z := by
    obtain ⟨u, hu⟩ := unit_small ht z
    rw [map_pow, ← hu]
    exact pair_ratio r hH hij u (by rw [hu, add_sub_cancel_left]; exact dvd_mul_right _ _)
  integral _ _ ha := lift_ratio ha
  common := by
    obtain ⟨u, hu, h12⟩ := separating_unit hr ht ht0
    have h2 : (r u.val)^2 ≠ 1 := fun he => h12 (by
      change (r u.val)^(2*6) = 1
      rw [pow_mul, he, one_pow])
    refine ⟨u.val^2-1, by rw [map_sub, map_pow, map_one]; exact sub_ne_zero.mpr h2, ?_⟩
    intro i j hij
    rw [add_sub_cancel, map_pow]
    exact pair_ratio r hH hij u hu

theorem invariants (hr : Function.Injective r) (ht : t ∈ maximalIdeal R) (ht0 : r t ≠ 0)
    (hH : principalSL t ≤ H) (X : Matrix n n F)
    (hX : ∀ g : H, Congr (ad (inclusion H r g) X) X) : Congr X 0 := by
  let M := lattice hr ht ht0 hH
  refine no_fixed_class M.torus.separates ?_ X hX
  intro i j hij
  exact ⟨_, _, M.mat i j hij 1, by rw [mul_one]; exact ht0⟩

theorem invariants_at_depth (hr : Function.Injective r) (ht : t ∈ maximalIdeal R)
    (ht0 : r t ≠ 0) (m : ℕ) (hm : 0 < m) (X : Matrix n n F)
    (hX : ∀ g : Graded.gamma (ι := n) (Ideal.span {t}) m,
      Congr (ad (inclusion _ r g) X) X) : Congr X 0 := by
  have htm : t^m ∈ maximalIdeal R := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact (maximalIdeal R).mul_mem_left _ ht
  apply invariants hr htm (by rw [map_pow]; exact pow_ne_zero _ ht0) _ _ hX
  intro g hg
  rw [principalSL, Graded.mem_gamma, Graded.Deep, pow_one] at hg
  rw [Graded.mem_gamma, Graded.Deep, Ideal.span_singleton_pow]
  exact hg

#print axioms invariants_at_depth
end NewProof.Diagonal
