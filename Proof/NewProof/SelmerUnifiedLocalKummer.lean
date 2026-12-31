module

public import NewProof.SelmerUnifiedKummer
public import NewProof.SelmerBrauer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Kummer exactness in every completion

Both finite and infinite places use the actual Galois algebraic
closure. The proof of exactness uses no cohomological input.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open NewProof.Moving.Number
variable (v : Place K) {m : ℕ} [NeZero m] {ξ : ClosureAt v} (hz : IsPrimitiveRoot ξ m)

lemma act_at (g : GroupAt v) (a : ZMod m) (h : autAt v g ξ = ξ ^ a.val) (x : ZMod m) :
    autUnit v g (roots hz x).toMul = (roots hz (a*x)).toMul := by
  apply Units.ext
  change autAt v g ((roots hz x).toMul).val = _
  rw [roots_val hz,map_pow,h,← pow_mul,← roots_cast hz,Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem local_kummer (ω : GroupAt v → (ZMod m)ˣ)
    (act : ∀ g, autAt v g ξ = ξ ^ (ω g).val.val)
    (c : GroupAt v → GroupAt v → ZMod m)
    (f : GroupAt v → (ClosureAt v)ˣ) (lc : IsLocallyConstant f)
    (eq : ∀ g h, (roots hz (c g h)).toMul = autUnit v g (f h) / f (g*h) * f g) :
    ∃ d : GroupAt v → ZMod m, IsLocallyConstant d ∧
      ∀ g h, (ω g).val * d h - d (g*h) + d g = c g h := by
  cases v with
  | inl v =>
    let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
    exact kummer_exact (F := v.adicCompletion K) (E := AlgebraicClosure (v.adicCompletion K))
      hz ω act c f lc eq
  | inr w =>
    let : CharZero w.Completion := Algebra.charZero_of_charZero K _
    exact kummer_exact (F := w.Completion) (E := AlgebraicClosure w.Completion) hz ω act c f lc eq

#print axioms local_kummer
end NewProof.Selmer.Unified
