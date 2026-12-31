module

public import GlobalProof.Curve
public import NewProof.LocalCyclotomic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section


/-!
# Cyclotomic action at every prime of a function field

The exponent in the Frobenius formula is the cardinality of the residue
field. We only use its congruence, never prescribe its exact value.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof.Local IsLocalRing
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K
local notation "ε" => cyclotomic K (AlgebraicClosure K) p

structure Cross (K : Type) [Field K] (p : ℕ) : Prop where
  pos : ringChar K ≠ 0
  ne : ringChar K ≠ p

variable (c : Cross K p)
omit [Fact p.Prime] in
include c in
theorem away (v : FinPrime K) : residueChar v ≠ p :=
  fun h => c.ne ((residueChar_eq c.pos v).symm.trans h)

include c in
theorem value (g : Γ) (a : ℕ)
    (h : ∀ r : ℕ, ∀ x : Ω, x^(p^r) = 1 → g x = x^a) : (cyclotomic K Ω p g).val = (a:ℤ_[p]) := by
  let : NeZero (p : K) := ⟨fun h => c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)⟩
  let : NeZero (p : Ω) := ⟨by
    rw [← map_natCast (algebraMap K Ω)]
    exact (map_ne_zero (algebraMap K Ω)).mpr (NeZero.ne (p : K))⟩
  let : ∀ r, HasEnoughRootsOfUnity Ω (p^r) := fun _ => inferInstance
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p^r)
  rw [map_natCast]
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have ht : g ζ = ζ ^ (PadicInt.toZModPow r (cyclotomic K Ω p g).val).val :=
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Γ Ω g) ζ hζ.pow_eq_one
  rw [← ht,h r ζ hζ.pow_eq_one,ZMod.val_natCast]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one).symm

include c in
theorem cyclo_inertia (a : Point K) (g : D a) (hg : g ∈ I a) :
    ε g.val = 1 := by
  apply Units.ext
  rw [Units.val_one, ← Nat.cast_one (R := ℤ_[p])]
  apply value c
  intro r x hx
  rw [pow_one]
  exact inertia_fixes (Fact.out : p.Prime) (away c a.v) a.liesOver g hg r x hx

include c in
theorem cyclo_frob (a : Point K) (g : D a) (hg : ArithmeticFrobenius a g) :
    (ε g.val).val = (norm a.v : ℤ_[p]) := by
  apply value c
  intro r x hx
  have hp := (Fact.out : p.Prime)
  have hm : ((p^r : ℕ) : ResidueField a.w) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (residue_nz hp (away c a.v) a.liesOver)
  have hxw : x ∈ a.w := by
    apply (a.w.valuation_le_one_iff _).mp
    apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ a.w.valuation x) (pow_ne_zero r hp.ne_zero)).mp
    rw [← map_pow,hx,map_one]
  let y : a.w := ⟨x,hxw⟩
  have hy : y^(p^r) = 1 := by
    apply a.w.subtype_injective
    rw [map_pow,map_one]
    exact hx
  have hy' : (g • y)^(p^r) = 1 := by
    rw [← smul_pow',hy,smul_one]
  have hy'' : (y^norm a.v)^(p^r) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hy,one_pow]
  have hr : residue a.w (g • y) = residue a.w (y^norm a.v) := by
    rw [ResidueField.residue_smul,map_pow,hg]
  have he := congrArg a.w.subtype (unique_root hm hy' hy'' hr)
  rw [map_pow] at he
  exact he

namespace Frame
variable (M : Frame K)
include c in
theorem cyclotomic_supported (S : Finset (FinPrime K)) : M.sites.Supported S ε := by
  rintro b _ _ ⟨g,hg,rfl⟩
  exact cyclo_inertia c b.1 g hg

include c in
theorem cyclotomic_norm (b : Branch K) :
    (ε (M.sites.φ b)).val = (norm (M.sites.prime b) : ℤ_[p]) := by
  change (ε ((M.φ b.1).val * (M.τ b.1).val ^ b.2)).val = _
  rw [map_mul,map_zpow,cyclo_inertia c _ _ (M.mem _),one_zpow,mul_one]
  exact cyclo_frob c b.1 _ (M.frobenius b.1)

theorem norm_one (m : ℕ) (v : FinPrime K) (hq : 1 ≤ norm v) (he : (norm v : ZMod m) = 1) :
    ∃ a, norm v = 1 + m*a := by
  rw [← Nat.cast_one (R := ZMod m)] at he
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hq).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).symm
  exact ⟨n,by omega⟩

include c in
theorem unity (r : ℕ) (b : Branch K)
    (he : cycloDigits K Ω p r (M.sites.φ b) = 1) :
    ∃ n, norm (M.sites.prime b) = 1 + p^r*n := by
  have h : PadicInt.toZModPow r (ε (M.sites.φ b)).val = 1 := congrArg Units.val he
  rw [M.cyclotomic_norm c b,map_natCast] at h
  exact norm_one _ _ (M.norm_gt _).le h

end Frame
#print axioms cyclo_inertia
#print axioms Frame.cyclotomic_norm
#print axioms Frame.unity
end GlobalProof.FF
end
