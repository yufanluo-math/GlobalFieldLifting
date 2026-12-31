module

public import AdicResidueBase
public import SpectralAdicProlongation
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section


noncomputable section

open IsDedekindDomain IsLocalRing Polynomial

namespace LiftingAudit.AdicResidueMinpoly

open CompletionCutoutResidue SpectralAdicProlongation

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K
local notation "k" => ResidueField O
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "κ" => ResidueField w
local notation "g_D" => toDecomposition K v

local instance : Algebra k κ :=
  (baseResidueMap K v w (comap_closureValuation K v)).toAlgebra

/-- Every residue element has a monic polynomial over the base residue
    field whose roots are reductions of conjugates under the actual
    absolute local Galois group. -/
theorem exists_conjugate_polynomial (y : κ) :
    ∃ P : k[X], P.Monic ∧ aeval y P = 0 ∧
      ∀ z : κ, aeval z P = 0 → ∃ g : Gal(Ω/F), g_D g • y = z := by
  classical
  obtain ⟨x, rfl⟩ := residue_surjective y
  let p := minpoly F x.val
  let Q := p.map (algebraMap F Ω)
  let i : w →+* Ω := ValuationSubring.subtype w
  let j : O →+* F := ValuationSubring.subtype O
  let j' : O →+* w := baseMap K v w (comap_closureValuation K v)
  have hInt : IsIntegral F x.val := Algebra.IsIntegral.isIntegral _
  have hp : p.Monic := minpoly.monic hInt
  have hQ : Q.Monic := hp.map _
  have hsplit : Q.Splits := Normal.splits (inferInstance : Normal F Ω) x.val
  have hroot (z : Ω) (hz : z ∈ Q.roots) : ∃ g : Gal(Ω/F), g x.val = z := by
    apply minpoly.exists_algEquiv_of_root' hInt.isAlgebraic
    rw [aeval_def, ← eval_map]
    exact (mem_roots hQ.ne_zero).mp hz
  let liftRoot : {z // z ∈ Q.roots} → w := fun z =>
    ⟨z.val, by
      obtain ⟨g, hg⟩ := hroot z.val z.property
      have heq : g x.val ∈ w := (g_D g • x).property
      exact hg ▸ heq⟩
  let t : w[X] := (Q.roots.attach.map fun z => X - C (liftRoot z)).prod
  have ht : t.map i = Q := by
    change (mapRingHom i) (Q.roots.attach.map fun z => X - C (liftRoot z)).prod = Q
    rw [map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, coe_mapRingHom, Polynomial.map_sub, map_X, map_C]
    change (Q.roots.attach.map fun z => X - C z.val).prod = Q
    rw [Multiset.attach_map_val' Q.roots (fun z : Ω => X - C z),
      ← hsplit.eq_prod_roots_of_monic hQ]
  have hpcoeff : p ∈ lifts j := (lifts_iff_coeff_lifts (f := j) p).mpr fun n => by
    have hin : p.coeff n ∈ O := by
      rw [← comap_closureValuation K v, ValuationSubring.mem_comap, ← coeff_map,
        ← show t.map i = p.map (algebraMap F Ω) from ht, coeff_map]
      exact (t.coeff n).property
    exact ⟨⟨p.coeff n, hin⟩, rfl⟩
  obtain ⟨p₀, hp₀⟩ := (lifts_iff_set_range (f := j) p).mp hpcoeff
  have hp₀monic : p₀.Monic :=
    (ValuationSubring.subtype_injective O).monic_map_iff.mpr (hp₀.symm ▸ hp)
  have hp₀t : p₀.map j' = t := by
    apply Polynomial.map_injective i (ValuationSubring.subtype_injective w)
    rw [Polynomial.map_map, ht, show i.comp j' = (algebraMap F Ω).comp j from rfl,
      ← Polynomial.map_map, hp₀]
  let r₀ := residue O
  let r₁ := residue w
  have hbar : t.map r₁ = (p₀.map r₀).map (algebraMap k κ) := by
    rw [← hp₀t, Polynomial.map_map, Polynomial.map_map]
    rfl
  have ht0 : t.eval x = 0 := by
    apply ValuationSubring.subtype_injective w
    rw [map_zero, ← eval₂_at_apply, ← eval_map, ht, eval_map]
    exact minpoly.aeval F x.val
  have hx : aeval (r₁ x) (p₀.map r₀) = 0 := by
    rw [aeval_def, ← eval_map, ← hbar, eval_map, eval₂_at_apply, ht0, map_zero]
  refine ⟨p₀.map r₀, hp₀monic.map _, hx, fun z hz => ?_⟩
  rw [aeval_def, ← eval_map, ← hbar] at hz
  have hprod : (((Q.roots.attach.map fun a => z - r₁ (liftRoot a))).prod : κ) = 0 := by
    change (evalRingHom z) ((mapRingHom r₁) (Q.roots.attach.map fun a => X - C (liftRoot a)).prod) =
      0 at hz
    simpa only [map_multiset_prod, Multiset.map_map, Function.comp_def, coe_mapRingHom,
      Polynomial.map_sub, map_X, map_C, coe_evalRingHom, eval_sub, eval_X, eval_C] using hz
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  obtain ⟨g, hg⟩ := hroot a.val a.property
  refine ⟨g, ?_⟩
  rw [← ResidueField.residue_smul, sub_eq_zero.mp ha]
  congr 1
  exact Subtype.ext hg

theorem isAlgebraic_residue : Algebra.IsAlgebraic k κ :=
  ⟨fun y => by
    obtain ⟨p, hp, hy, _⟩ := exists_conjugate_polynomial K v y
    exact ⟨p, hp.ne_zero, hy⟩⟩

#print axioms exists_conjugate_polynomial
#print axioms isAlgebraic_residue

end LiftingAudit.AdicResidueMinpoly
