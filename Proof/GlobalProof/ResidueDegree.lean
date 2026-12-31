module

public import GlobalProof.ResidueDegreeField
public import GlobalProof.ResidueDegreeFinite
public import GlobalProof.ProlongTest
public import GlobalProof.LocalFrameResidue

@[expose] public section


/-!
# Arithmetic Frobenius and the unramified quotient

The decomposition group acts continuously on each residue class.
Its action fixes the residue field of the ground field and has kernel
equal to inertia. Apply the cyclic-coordinate argument for an algebraic
closure of a finite field.
-/
noncomputable section
namespace GlobalProof.FF
open IsLocalRing Polynomial
variable {K : Type} [Field K] {a : Point K}
local notation "Ω" => AlgebraicClosure K

private theorem residue_lc (r : ResidueField a.w) :
    IsLocallyConstant (fun h : D a => h • r) := by
  obtain ⟨x,rfl⟩ := residue_surjective r
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [((gal_eval_lc K x.val).comp_continuous
    (continuous_subtype_val (p:=fun z : Gal(AlgebraicClosure K/K) => z ∈ D a))).eventually_eq g]
      with h he
  have e : h • x = g • x := Subtype.ext he
  rw [← ResidueField.residue_smul,← ResidueField.residue_smul,e]

theorem residue_degree (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] {g : D a} (hg : ArithmeticFrobenius a g) :
    NewProof.Local.Unramified (I a) g := by
  let : CompactSpace (D a) := GlobalProof.decomposition_compact K a.w
  let : Finite (ResidueField a.v.val) := GlobalProof.finite_residue F a.v
  let : IsAlgClosed (ResidueField a.w) := ResidueDegree.residue_closed a.w
  let j : a.v.val →+* a.w := ((algebraMap K Ω).comp a.v.val.subtype).codRestrict a.w
    (fun x => show x.val ∈ a.w.comap (algebraMap K Ω) from a.liesOver.symm ▸ x.property)
  let : IsLocalHom j := by
    constructor
    intro x hx
    apply notMem_maximalIdeal.mp
    intro he
    apply notMem_maximalIdeal.mpr hx
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    change algebraMap K Ω x.val ∈ a.w.nonunits
    rw [← Prolong.small_comap,a.liesOver]
    exact ValuationSubring.coe_mem_nonunits_iff.mpr he
  let k := ResidueField a.v.val
  let l := ResidueField a.w
  let : Algebra k l := (ResidueField.map j).toAlgebra
  let : Algebra.IsAlgebraic k l := by
    constructor
    intro r
    by_cases h : r = 0
    · rw [h]; exact isAlgebraic_zero
    obtain ⟨m,hm,hr⟩ := a.torsion F r h
    have hn : m ≠ 0 := by rintro rfl; simp at hm
    exact ⟨X^m - C (1:k),(monic_X_pow_sub_C _ hn).ne_zero,by simp [hr]⟩
  let u := MulSemiringAction.toRingAut (D a) l
  have fixes (h : D a) (c : k) : u h (algebraMap k l c) = algebraMap k l c := by
    obtain ⟨x,rfl⟩ := residue_surjective c
    change h • ResidueField.map j (residue a.v.val x) = ResidueField.map j (residue a.v.val x)
    rw [ResidueField.map_residue,← ResidueField.residue_smul]
    exact congrArg (residue a.w) (Subtype.ext (h.val.commutes x.val))
  let f : D a →* Gal(l/k) := MonoidHom.mk'
    (fun h => AlgEquiv.ofRingEquiv (f:=u h) (fixes h))
    (fun h t => DFunLike.ext _ _ (fun x => DFunLike.congr_fun (map_mul u h t) x))
  have ker : f.ker = I a := by
    ext h
    change f h = 1 ↔ u h = 1
    exact ⟨fun e => DFunLike.ext _ _ (fun x => DFunLike.congr_fun e x),
      fun e => DFunLike.ext _ _ (fun x => DFunLike.congr_fun e x)⟩
  rw [← ker]
  exact ResidueDegree.unramified (f:=f) (fun z => residue_lc z) hg

#print axioms residue_degree

end GlobalProof.FF
end
