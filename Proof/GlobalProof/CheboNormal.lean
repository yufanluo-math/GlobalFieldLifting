module

public import GlobalProof.CheboTransfer
public import GlobalProof.CheboGenerator

@[expose] public section


/-!
# Frobenius in a finite normal extension

Multiply an integral residue generator by an element detecting the
decomposition group. A conjugate inducing the q-th power on the new
generator has nonzero residue, so belongs to the decomposition group.
No separability of this finite normal extension is required.
-/
noncomputable section
namespace GlobalProof.FF.Chebo
open IsLocalRing
open scoped Pointwise
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem stabilizes {g : Gal(L/K)} {w : ValuationSubring L} (hg : ∀ x, g x ∈ w ↔ x ∈ w) :
    g ∈ w.decompositionSubgroup K := by
  apply MulAction.mem_stabilizer_iff.mpr
  apply ValuationSubring.ext
  intro x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change g.symm x ∈ w ↔ x ∈ w
  simpa only [g.apply_symm_apply] using (hg (g.symm x)).symm

theorem normal_frobenius [FiniteDimensional K L] [Normal K L]
    {v : ValuationSubring K} {w : ValuationSubring L}
    [Finite (ResidueField v)] [Finite (ResidueField w)]
    (hw : w.comap (algebraMap K L) = v) :
    ∃ g : Gal(L/K), (∀ x, g x ∈ w ↔ x ∈ w) ∧
      ∀ x ∈ w, g x - x ^ Nat.card (ResidueField v) ∈ w.nonunits := by
  let q := Nat.card (ResidueField v)
  obtain ⟨b,hb,nz,gen⟩ := generator w
  obtain ⟨t,ht⟩ := stabilizer_test K w
  let u : w := ⟨t,(ht 1).mem⟩
  have hu : residue w u = 1 := by
    rw [← sub_eq_zero,← map_one (residue w),← map_sub,residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp ((ht 1).1 (fun _ => Iff.rfl))
  let z := u*b
  have hz : residue w z = residue w b := by
    rw [show z = u*b from rfl,map_mul,hu,one_mul]
  have integral (g : Gal(L/K)) : g z.val ∈ w := by
    change g (t*b.val) ∈ w
    rw [map_mul]
    exact mul_mem (ht g).mem (hb g.toRingEquiv)
  obtain ⟨g,hg⟩ := residue_conjugate hw z.val integral
  have stable : ∀ x, g x ∈ w ↔ x ∈ w := by
    by_contra h
    have bad : g z.val ∈ w.nonunits := by
      change g (t*b.val) ∈ w.nonunits
      rw [map_mul]
      exact Prolong.small_mul ((ht g).2 h) (hb g.toRingEquiv)
    have hn : z.val ^ q ∈ w.nonunits := by
      simpa only [sub_sub_cancel] using sub_mem bad hg
    have zero : residue w (z^q) = 0 :=
      (residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hn)
    rw [map_pow,hz] at zero
    exact pow_ne_zero q nz zero
  let d : w.decompositionSubgroup K := ⟨g,stabilizes stable⟩
  have gen_eq : d • residue w z = (residue w z) ^ q := by
    rw [← ResidueField.residue_smul,← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp hg
  have act (r : ResidueField w) : d • r = r ^ q := by
    by_cases hr : r = 0
    · have hq : q ≠ 0 := Nat.card_pos.ne'
      rw [hr,smul_zero,zero_pow hq]
    obtain ⟨m,hm⟩ := gen r hr
    rw [← hz] at hm
    let j := MulSemiringAction.toRingAut (w.decompositionSubgroup K) (ResidueField w) d
    have he : j (residue w z) = (residue w z) ^ q := gen_eq
    change j r = _
    rw [← hm,map_pow,he,pow_right_comm]
  refine ⟨g,stable,fun x hx => ?_⟩
  let a : w := ⟨x,hx⟩
  have small : d • a - a ^ q ∈ maximalIdeal w := by
    rw [← residue_eq_zero_iff,map_sub,map_pow,ResidueField.residue_smul,act,sub_self]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr small

#print axioms normal_frobenius
end GlobalProof.FF.Chebo
end
