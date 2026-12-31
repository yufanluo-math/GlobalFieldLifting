module

public import GlobalProof.Targets
public import GlobalProof.QuadSign

@[expose] public section


/-!
# Restriction of quadratic characters on global function fields

Every finite list of locally constant signs on the actual decomposition
groups extends to one locally constant global sign in odd characteristic.
-/
noncomputable section
namespace GlobalProof.FF
open Quad
variable {K : Type} [Field K] {p : ℕ}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K

theorem quadraticApproximation (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (c : Cross K 2)
    (S : Finset (FinPrime K)) : QuadraticApproximation S := by
  intro s hs
  choose x hx he using fun v : S => eigenvector v.val (s v) (hs v)
  let t : S → Ω := fun v => (x v)^2
  have ht (v : S) : t v ≠ 0 := pow_ne_zero 2 (hx v)
  have hf (v : S) (g : D (base v.val)) : g.val (t v) = t v :=
    square_fixed _ _ (he v) g
  obtain ⟨b,hb⟩ := all_conjugates F S t ht hf
  obtain ⟨a,d,hd,ha,hr⟩ := descend c S t b hb
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hfix (g : Γ) : g (z^2) = z^2 := by rw [hz,ha]
  refine ⟨rootSign z hfix,rootSign_lc z hfix,fun v => ?_⟩
  apply rootSign_local c v.val (s v) (x v) (hx v) (he v) z hfix hd
  rw [hz]
  exact hr v

theorem Cross.signs (c : Cross K p) (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (S : Finset (FinPrime K)) :
    p = 2 → QuadraticApproximation S := by
  rintro rfl
  exact quadraticApproximation F c S

theorem Cross.all_signs (c : Cross K p) (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] :
    p = 2 → ∀ S : Finset (FinPrime K), QuadraticApproximation S :=
  fun h S => c.signs F S h

#print axioms Cross.all_signs
#print axioms quadraticApproximation
#print axioms Cross.signs
end GlobalProof.FF
end
