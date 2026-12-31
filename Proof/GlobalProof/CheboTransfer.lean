module

public import GlobalProof.ProlongFinite
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-!
# A conjugate above a prescribed residue Frobenius

Let z have integral conjugates in a normal extension. The coefficients
of its minimal polynomial are integral. Its reduction vanishes at the
q-th power of the residue of z, so a conjugate of z has this residue.
This remains true with repeated roots.
-/
noncomputable section
namespace GlobalProof.FF.Chebo
open Polynomial IsLocalRing
open scoped Classical
variable {K L : Type} [Field K] [Field L] {w : ValuationSubring L}

private theorem coeff_mem (s : Multiset L) (h : ∀ x ∈ s, x ∈ w) (n : ℕ) :
    ((s.map (fun x => X - C x)).prod : L[X]).coeff n ∈ w := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split <;> simp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,coeff_mul]
    apply sum_mem
    intro j _
    apply mul_mem _ (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)) _)
    rw [coeff_sub,coeff_X,coeff_C]
    have hx := h x (Multiset.mem_cons_self _ _)
    split <;> split <;> simp [hx, sub_mem]

private theorem small_factor (s : Multiset L) (h : ∀ x ∈ s, x ∈ w) (hs : s.prod ∈ w.nonunits) :
    ∃ x ∈ s, x ∈ w.nonunits := by
  by_contra he
  have val : ∀ x ∈ s, w.valuation x = 1 := by
    intro x hx
    refine le_antisymm ((w.valuation_le_one_iff x).mpr (h x hx)) (le_of_not_gt ?_)
    exact fun hl => he ⟨x,hx,w.mem_nonunits_iff.mpr hl⟩
  have eq : w.valuation s.prod = 1 := by
    clear h hs he
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.prod_cons,map_mul,val x (Multiset.mem_cons_self _ _),one_mul]
      exact ih (fun y hy => val y (Multiset.mem_cons_of_mem hy))
  exact (w.mem_nonunits_iff.mp hs).ne eq

variable [Algebra K L] {v : ValuationSubring K} [Finite (ResidueField v)]

private theorem residue_power (hw : w.comap (algebraMap K L) = v) :
    ∃ φ : ResidueField w →+* ResidueField w,
      (∀ x, φ x = x ^ Nat.card (ResidueField v)) ∧
      ∀ (y : w) (x : K), y.val = algebraMap K L x →
        φ (residue w y) = residue w y := by
  let j : v →+* w := ((algebraMap K L).comp v.subtype).codRestrict w
    (fun x => show x.val ∈ w.comap (algebraMap K L) from hw.symm ▸ x.property)
  let : IsLocalHom j := by
    constructor
    intro a h
    apply notMem_maximalIdeal.mp
    intro ha
    apply notMem_maximalIdeal.mpr h
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    change algebraMap K L a.val ∈ w.nonunits
    rw [← Prolong.small_comap,hw]
    exact ValuationSubring.coe_mem_nonunits_iff.mpr ha
  let : Algebra (ResidueField v) (ResidueField w) := (ResidueField.map j).toAlgebra
  let : Fintype (ResidueField v) := Fintype.ofFinite _
  let φ := FiniteField.frobeniusAlgHom (ResidueField v) (ResidueField w)
  refine ⟨φ.toRingHom,fun x => ?_,fun y x he => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    rfl
  · have hx : x ∈ v := by rw [← hw,ValuationSubring.mem_comap,← he]; exact y.property
    have eq : y = j ⟨x,hx⟩ := Subtype.ext he
    rw [eq,← ResidueField.map_residue]
    exact φ.commutes _

private theorem frob_eval (hw : w.comap (algebraMap K L) = v)
    (z : w) (P : K[X]) (hp : aeval (z:L) P = 0)
    (h : ∀ n, algebraMap K L (P.coeff n) ∈ w) :
    aeval ((z:L) ^ Nat.card (ResidueField v)) P ∈ w.nonunits := by
  obtain ⟨φ,hφ,fix⟩ := residue_power hw
  let c (j : ℕ) : w := ⟨_,h j⟩
  let t (x : w) := ∑ j ∈ P.support, c j * x^j
  have eval (x : w) : w.subtype (t x) = aeval (x:L) P := by
    simp only [t,map_sum,map_mul,map_pow,aeval_def,eval₂_eq_sum,sum_def]
    rfl
  have zero : t z = 0 := Subtype.ext ((eval z).trans hp)
  have small : t (z ^ Nat.card (ResidueField v)) ∈ maximalIdeal w := by
    rw [← residue_eq_zero_iff]
    have eq : φ (residue w (t z)) = 0 := by rw [zero,map_zero,map_zero]
    simp only [t,map_sum,map_mul,map_pow,fun j => fix (c j) (P.coeff j) rfl,hφ (residue w z)] at eq ⊢
    exact eq
  have e : aeval ((z:L) ^ Nat.card (ResidueField v)) P =
      w.subtype (t (z ^ Nat.card (ResidueField v))) := (eval (z ^ Nat.card (ResidueField v))).symm
  rw [e]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr small

theorem residue_conjugate [Normal K L] (hw : w.comap (algebraMap K L) = v)
    (z : L) (h : ∀ g : Gal(L/K), g z ∈ w) :
    ∃ g : Gal(L/K), g z - z ^ Nat.card (ResidueField v) ∈ w.nonunits := by
  let P := minpoly K z
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  have hs : (P.map (algebraMap K L)).Splits := Normal.splits inferInstance z
  have conj (x : L) (hx : x ∈ P.aroots L) : ∃ g : Gal(L/K), g z = x :=
    minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic z) (mem_aroots.mp hx).2
  have roots (x : L) (hx : x ∈ P.aroots L) : x ∈ w := by
    obtain ⟨g,rfl⟩ := conj x hx
    exact h g
  have coeff (n : ℕ) : algebraMap K L (P.coeff n) ∈ w := by
    rw [← coeff_map,hs.eq_prod_roots_of_monic (hm.map _)]
    exact coeff_mem _ roots n
  let q := Nat.card (ResidueField v)
  have hz : z ∈ w := h 1
  have e := frob_eval hw ⟨z,hz⟩ P (minpoly.aeval K z) coeff
  rw [hs.aeval_eq_prod_aroots_of_monic hm] at e
  have factors : ∀ x ∈ (P.aroots L).map (z^q - ·), x ∈ w := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact sub_mem (pow_mem hz _) (roots y hy)
  obtain ⟨x,hx,hsmall⟩ := small_factor _ factors e
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨g,rfl⟩ := conj y hy
  refine ⟨g,?_⟩
  rw [← neg_sub]
  exact neg_mem hsmall

#print axioms residue_conjugate
end GlobalProof.FF.Chebo
end
