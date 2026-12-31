module

public import GlobalProof.FFScalarBrauer

@[expose] public section


/-!
# Shared finite-module input for the temporary-prime and Selmer arguments

No separate reciprocity law or scalar transpose hypothesis is needed.
The scalar inputs apply at every positive exponent, including two.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Temporary.PT NewProof.Moving.Number NewProof.Local
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000

variable {K : Type} [Field K] {M : Frame K} {p j : ℕ} [Fact p.Prime]
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K
local notation "ε" => cyclotomic K (AlgebraicClosure K) p
local notation "ε[" j "]" => cycloDigits K (AlgebraicClosure K) p j

/-- The finite-module theorems, local invariants on scalar H² and
the local Kummer and cyclic algebra normalization. -/
def Arithmetic (M : Frame K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ ν : Invariant K, (∀ (R : Type) [CommRing R], Common p ν R) ∧
    ∀ j : ℕ, 0 < j →
    ∃ J : ScalarInvariants M.sites (cycloDigits K Ω p j),
      Coordinates M ν J ∧ (∀ b, Function.Injective (J b)) ∧
        CyclicInput M (cycloDigits K Ω p j) (extended J)

theorem Arithmetic.selmer (h : Arithmetic M p) (R : Type) [CommRing R] :
    ∃ inv, FFTheorems (GlobalProof.FF.places K) ε R inv := by
  obtain ⟨ν,H,_⟩ := h
  exact ⟨fixed ν,(H R).standard⟩

theorem reduction_unique (φ : ℤ_[p] →+* ZMod (p^j)) : φ = PadicInt.toZModPow j := by
  apply RingHom.ext
  intro x
  have h : x - ((PadicInt.toZModPow j x).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow j) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  have w := congrArg φ ha
  rw [map_sub,map_natCast,ZMod.natCast_zmod_val,map_mul,map_pow,map_natCast,
    ← Nat.cast_pow,ZMod.natCast_self,zero_mul,sub_eq_zero] at w
  exact w

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
  (c : Cross K p) (T : Transitive K)
include F c

theorem Arithmetic.level (h : Arithmetic M p) (j : ℕ) (hj : 0 < j) :
    ScalarInput M T (ε[j]) := by
  obtain ⟨ν,H,localData⟩ := h
  obtain ⟨J,co,inj,kum⟩ := localData j hj
  exact ⟨extended J,((H (ZMod (p^j))).brauer F T c J co inj).law,kum,
    (H (ZMod (p^j))).quotient T c J co⟩

theorem Arithmetic.map (h : Arithmetic M p) (j : ℕ) (hj : 0 < j) (m : ℕ)
    [NeZero m] (hm : m = p^j) (φ : ℤ_[p] →+* ZMod m) :
    ScalarInput M T ((Units.map φ.toMonoidHom).comp ε) := by
  subst m
  rw [reduction_unique φ]
  exact h.level F c T j hj

theorem Arithmetic.duality (h : Arithmetic M p) : DualityInput M T p where
  first := h.map F c T 1 (by decide) p (pow_one p).symm PadicInt.toZMod
  higher j hj := h.level F c T j (by omega)

#print axioms Arithmetic.selmer
#print axioms Arithmetic.level
#print axioms Arithmetic.duality
#check Arithmetic.duality
end GlobalProof.FF.Scalar
end
