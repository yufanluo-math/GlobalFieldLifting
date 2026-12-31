module

public import GlobalProof.OCConstants

@[expose] public section


/-!
# A power of arithmetic Frobenius on the actual absolute group

Let K be a finite extension of F(t), with F finite. Restricting powers
of Frobenius to K gives finitely many embeddings. A positive power
therefore fixes K pointwise. This avoids assuming that F is the full
field of constants, or that the extension of F(t) is separable.
-/

noncomputable section
namespace GlobalProof.OC
open NewProof.Cyclotomic

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000

/-- A positive power fixes any finite intermediate extension. -/
private theorem power_fixes (X K Ω : Type) [Field X] [Field K] [Field Ω]
    [Algebra X K] [FiniteDimensional X K] [Algebra K Ω] [Algebra X Ω]
    [IsScalarTower X K Ω] (g : Gal(Ω/X)) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : K, (g ^ n) (algebraMap K Ω y) = algebraMap K Ω y := by
  let f : ℕ → (K →ₐ[X] Ω) := fun n =>
    (g ^ n).toAlgHom.comp (IsScalarTower.toAlgHom X K Ω)
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hh : ∃ a b : ℕ, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨a,b,hlt,hab⟩ := hh
  refine ⟨b-a,Nat.sub_pos_of_lt hlt,fun y => ?_⟩
  apply (g ^ a).injective
  change (g ^ a * g ^ (b-a)) (algebraMap K Ω y) = _
  rw [← pow_add, Nat.add_sub_of_le hlt.le]
  exact DFunLike.congr_fun hab.symm y

/-- The required integer value belongs to the actual cyclotomic image. -/
theorem exists_integer_value (p : ℕ) [Fact p.Prime] (F K : Type) [Field F] [Finite F]
    [Field K] [Algebra (RatFunc F) K] [FunctionField F K] (hp : (p : K) ≠ 0) :
    ∃ g : Gal(AlgebraicClosure K/K), ∃ q : ℕ, 1 < q ∧ (epsilon p K g : ℤ_[p]) = q := by
  let X := RatFunc F
  let Ω := AlgebraicClosure K
  let : Fintype F := Fintype.ofFinite _
  let : Algebra.IsAlgebraic X Ω := Algebra.IsAlgebraic.trans X K Ω
  obtain ⟨g,i,hg⟩ := arithmetic_frobenius F Ω
  obtain ⟨n,hn,hfix⟩ := power_fixes X K Ω g
  let σ : Gal(Ω/K) := AlgEquiv.ofRingEquiv (f := (g^n).toRingEquiv) hfix
  let q := Fintype.card F
  have hf (m : ℕ) (x : AlgebraicClosure F) : (g ^ m) (i x) = (i x) ^ (q ^ m) := by
    induction m with
    | zero => rw [pow_zero,pow_zero,pow_one]; rfl
    | succ m ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,hg,pow_succ',pow_mul]
  refine ⟨σ,q^n,one_lt_pow₀ Fintype.one_lt_card hn.ne',?_⟩
  have hF : (p : F) ≠ 0 := by
    intro hp'
    have h' := congrArg ((algebraMap X K).comp (algebraMap F X)) hp'
    exact hp (by simpa only [map_natCast,map_zero] using h')
  let : NeZero (p : AlgebraicClosure F) :=
    ⟨by simpa only [map_natCast,map_zero] using (algebraMap F (AlgebraicClosure F)).injective.ne hF⟩
  let : ∀ r, HasEnoughRootsOfUnity (AlgebraicClosure F) (p^r) := fun _ => inferInstance
  let : NeZero (p : Ω) :=
    ⟨by simpa only [map_natCast,map_zero] using (algebraMap K Ω).injective.ne hp⟩
  let : ∀ r, HasEnoughRootsOfUnity Ω (p^r) := fun _ => inferInstance
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (p^r)
  have hι := hζ.map_of_injective (f := i) i.injective
  rw [map_natCast]
  apply ZMod.val_injective
  apply hι.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have ht : σ (i ζ) = (i ζ) ^ (PadicInt.toZModPow r (epsilon p K σ).val).val :=
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Gal(Ω/K) Ω σ) (i ζ) hι.pow_eq_one
  rw [← ht, ZMod.val_natCast]
  exact (hf n ζ).trans (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hι.pow_eq_one).symm

#print axioms exists_integer_value
end GlobalProof.OC
end
