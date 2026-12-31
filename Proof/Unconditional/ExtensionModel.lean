module

public import GlobalProof.Frob

@[expose] public section


/-!
# Arithmetic data for finite-index restriction

The open subgroup is a ramification quotient of a finite function
field extension. The two compatibility statements describe restriction
at each prime upstairs and the orbits of local groups on right cosets.
-/
noncomputable section
namespace GlobalProof.FF.Extension
set_option maxHeartbeats 800000
set_option maxRecDepth 9500
set_option synthInstance.maxHeartbeats 100000
set_option Elab.async false

structure Model (F K : Type) [Field K] [Field F] (p : ℕ) {S : Finset (FinPrime K)}
    (J : Subgroup ((places K).group S)) where
  E : Type
  [field : Field E]
  [alg : Algebra (RatFunc F) E]
  [ff : FunctionField F E]
  cross : Cross E p
  root : ∃ z : E, IsPrimitiveRoot z p
  T : Finset (FinPrime E)
  ne : T.Nonempty
  e : (places E).group T ≃* J
  ce : Continuous e
  cs : Continuous e.symm

attribute [instance] Model.field Model.alg Model.ff

structure Compatible {F K : Type} [Field K] [Field F] {p : ℕ} {S : Finset (FinPrime K)}
    {J : Subgroup ((places K).group S)} (M : Model F K p J) : Prop where
  local_image : ∀ w : M.T, ∃ (v : S) (a : (places K).group S)
    (l : localGroup w.val →* localGroup v.val), Continuous l ∧ ∀ g,
      (M.e ((places M.E).proj M.T g.val)).val =
        a * ((places K).proj S (l g).val) * a⁻¹
  orbits : ∃ mark : S → (places K).group S → M.T, ∀ v v' a b,
    mark v a = mark v' b → v = v' ∧
      ∃ j : J, ∃ x : localGroup v.val, j.val * a * (places K).proj S x.val = b

#print axioms Compatible
end GlobalProof.FF.Extension
end
