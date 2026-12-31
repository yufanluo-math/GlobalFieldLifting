module

public import GlobalProof.ProlongFinite
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-!
# An integral lift of a residue generator

For a valuation ring with residue field of order m, the function
x / (1 - x + x^m) is integral at every argument. On integral elements
it induces the identity on residues. Thus any lift of a generator of
the multiplicative residue group can be made integral at all conjugates.
-/
noncomputable section
namespace GlobalProof.FF.Chebo
open IsLocalRing
variable {K L : Type} [Field K] [Field L] {w : ValuationSubring L}

private theorem regular [Fintype (ResidueField w)] (a : w) :
    ∃ b : w, (b : L) = (a : L) / (1 - (a : L) + (a : L) ^ Fintype.card (ResidueField w)) ∧
      residue w b = residue w a := by
  let d : w := 1 - a + a ^ Fintype.card (ResidueField w)
  have hr : residue w d = 1 := by
    simp only [d,map_add,map_sub,map_one,map_pow,FiniteField.pow_card,sub_add_cancel]
  obtain ⟨c,hc⟩ := ((residue_ne_zero_iff_isUnit d).mp (hr ▸ (by exact one_ne_zero))).exists_right_inv
  have e : residue w c = 1 := by
    have h := congrArg (residue w) hc
    rwa [map_mul,hr,one_mul,map_one] at h
  have hdc : (d:L) * c = 1 := congrArg w.subtype hc
  have hn := left_ne_zero_of_mul_eq_one hdc
  refine ⟨a*c,?_,by rw [map_mul,e,mul_one]⟩
  change (a : L) * c = (a : L) / (d:L)
  rw [div_eq_mul_inv,show (d:L)⁻¹ = c from
    mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans hdc.symm)]

private theorem regular_mem [Fintype (ResidueField w)] (x : L) :
    x / (1 - x + x ^ Fintype.card (ResidueField w)) ∈ w := by
  by_cases hx : x ∈ w
  · obtain ⟨b,hb,_⟩ := regular (w:=w) ⟨x,hx⟩
    exact hb ▸ b.property
  · have h : 1 < w.valuation x := lt_of_not_ge (mt (w.valuation_le_one_iff x).mp hx)
    have hp : w.valuation x < w.valuation (x ^ Fintype.card (ResidueField w)) := by
      rw [map_pow]
      exact lt_self_pow₀ h Fintype.one_lt_card
    have hd : w.valuation (1 - x) < w.valuation (x ^ Fintype.card (ResidueField w)) :=
      w.valuation.map_sub_lt (by rw [map_one];exact h.trans hp) hp
    rw [← w.valuation_le_one_iff,map_div₀,w.valuation.map_add_eq_of_lt_right hd,
      div_le_one₀ ((zero_lt_one.trans h).trans hp)]
    exact hp.le

theorem generator (w : ValuationSubring L) [Finite (ResidueField w)] :
    ∃ b : w, (∀ g : L ≃+* L, g b.val ∈ w) ∧ residue w b ≠ 0 ∧
      ∀ t : ResidueField w, t ≠ 0 → ∃ n : ℕ, (residue w b)^n = t := by
  let : Fintype (ResidueField w) := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := IsCyclic.exists_monoid_generator (α := (ResidueField w)ˣ)
  obtain ⟨a,ha⟩ := residue_surjective u.val
  obtain ⟨b,hb,e⟩ := regular a
  refine ⟨b,fun g => ?_,?_,fun t ht => ?_⟩
  · rw [hb,map_div₀,map_add,map_sub,map_one,map_pow]
    exact regular_mem (g a.val)
  · rw [e,ha]; exact u.ne_zero
  · obtain ⟨n,hn⟩ := hu (Units.mk0 t ht)
    rw [e,ha]
    exact ⟨n,congrArg Units.val hn⟩

variable [Algebra K L] [Normal K L] [FiniteDimensional K L]

/-- One element whose conjugates have residue 1 on the decomposition
group and residue 0 off it. -/
theorem stabilizer_test (K : Type) [Field K] [Algebra K L] [Normal K L]
    [FiniteDimensional K L] (w : ValuationSubring L) :
    ∃ t : L, ∀ g : Gal(L/K), Prolong.Indicator w (g t) (∀ x, g x ∈ w ↔ x ∈ w) := by
  classical
  have witness (g : Gal(L/K)) :
      ∃ x : L, (g x ∈ w ↔ x ∈ w) → ∀ y : L, g y ∈ w ↔ y ∈ w := by
    by_cases h : ∀ y : L, g y ∈ w ↔ y ∈ w
    · exact ⟨0,fun _ => h⟩
    · obtain ⟨x,hx⟩ := not_forall.mp h
      exact ⟨x,fun he => (hx he).elim⟩
  choose x hx using witness
  let s := (Set.finite_range x).toFinset
  obtain ⟨t,ht⟩ := Prolong.finite_test (w.comap (algebraMap K L)) w s
  refine ⟨t,fun g => ?_⟩
  have h : (w.comap g.toRingHom).comap (algebraMap K L) = w.comap (algebraMap K L) := by
    rw [ValuationSubring.comap_comap]
    have eq : g.toRingHom.comp (algebraMap K L) = algebraMap K L := RingHom.ext g.commutes
    rw [eq]
  have e := Prolong.Indicator.map g.toRingHom (ht _ h)
  refine ⟨fun hg => e.1 (fun y _ => hg y), fun hg => e.2 (fun h' => hg (hx g ?_))⟩
  exact h' (x g) ((Set.finite_range x).mem_toFinset.mpr ⟨g,rfl⟩)

#print axioms generator
#print axioms stabilizer_test
end GlobalProof.FF.Chebo
end
