module

public import Unconditional.EulerCyclic
public import GlobalProof.ResidueDegree

@[expose] public section


/-!
# A rational prime after adjoining constants

We choose a power of a single arithmetic Frobenius which fixes the
extension. The induced equation on the residue field identifies it
with the new field of constants.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

open IsLocalRing

theorem frob_iterate {a : Point K} {σ : D a} (hf : ArithmeticFrobenius a σ)
    (t : ℕ) (r : ResidueField a.w) : (σ^t) • r = r ^ (norm a.v ^ t) := by
  induction t with
  | zero => rw [pow_zero,pow_zero,pow_one,one_smul]
  | succ t ih =>
    rw [pow_succ',mul_smul,ih,hf,← pow_mul,← pow_succ]

theorem rational_prime {a : Point K} {σ : D a} (hf : ArithmeticFrobenius a σ)
    (t : ℕ) (M : IntermediateField K Ω) (k : Type) [Field k] [Finite k] [Algebra k M]
    (hcard : Nat.card k = norm a.v ^ t) (fixed : σ.val ^ t ∈ M.fixingSubgroup) :
    ∃ P : Place k M, P.deg = 1 := by
  let i := algebraMap M Ω
  let w := a.w.comap i
  have hn : w ≠ ⊤ := by
    intro e
    apply a.v.property
    rw [← a.liesOver]
    apply top_unique
    intro x _
    have h : algebraMap K M x ∈ w := by rw [e]; trivial
    exact h
  let P := intrinsicPrime k (⟨w,hn⟩ : FinPrime M)
  let j : w →+* a.w := (i.comp w.subtype).codRestrict a.w (fun x => x.property)
  let : IsLocalHom j := by
    constructor
    intro x hx
    apply notMem_maximalIdeal.mp
    intro he
    apply notMem_maximalIdeal.mpr hx
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    change i x.val ∈ a.w.nonunits
    rw [← Prolong.small_comap]
    exact ValuationSubring.coe_mem_nonunits_iff.mpr he
  have hpow (r : ResidueField w) : r ^ Nat.card k = r := by
    apply (ResidueField.map j).injective
    rw [map_pow,hcard,← frob_iterate hf t]
    obtain ⟨x,rfl⟩ := residue_surjective r
    rw [ResidueField.map_residue,← ResidueField.residue_smul]
    apply congrArg (residue a.w)
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff M _).mp fixed x.val.val x.val.property
  refine ⟨P,?_⟩
  change finrank k P.ResidueField = 1
  rw [finrank_eq_one_iff_of_nonzero' (1 : P.ResidueField) one_ne_zero]
  intro r
  have h : r ∈ Set.range (algebraMap k P.ResidueField) :=
    GroundTheory.LocalField.mem_range_of_pow_card_eq_self (hpow r)
  obtain ⟨y,hy⟩ := h
  exact ⟨y,by rw [Algebra.smul_def,mul_one,hy]⟩

#print axioms rational_prime

end GlobalProof.FF.EulerGrowth
end
