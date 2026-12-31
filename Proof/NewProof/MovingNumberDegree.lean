module

public import NewProof.MovingNumberValuation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The degree and cyclotomic action through actual local embeddings. -/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}

open Inertia GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {ζ : AlgebraicClosure K} {ε : Gal(Ω/K) →* (ZMod m)ˣ}
  {inv : Invariants (M.sites Ω) m} [NeZero m]


def degree (m : ℕ) [NeZero m] (v : FinPlace K) (x : FinGroup v) : ZMod m :=
  ProfiniteInteger.proj ⟨m,NeZero.pos m⟩ (finDegree v x).toAdd

theorem degree_mul (v : FinPlace K) (x y : FinGroup v) :
    degree m v (x*y) = degree m v x + degree m v y := by
  unfold degree
  rw [map_mul]
  exact map_add _ _ _

theorem degree_lc (v : FinPlace K) : IsLocallyConstant (degree m v) := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  have hc : Continuous (finDegree v) := continuous_unramifiedDegree
  exact (IsLocallyConstant.of_discrete (id : ZMod m → ZMod m)).comp_continuous
    ((ProfiniteInteger.continuous_proj ⟨m,NeZero.pos m⟩).comp (continuous_toAdd.comp hc))

theorem degree_zero (v : FinPlace K) (x : FinGroup v) (h : x ∈ finInertia v) :
    degree m v x = 0 := by
  rw [degree,show finDegree v x = 1 from h]
  exact map_zero _

theorem degree_frob (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :
    degree m v (M.frob v i z) = 1 := by
  rw [degree,M.frob_degree]
  exact map_one _

def ActsOnRoots (ε : Gal(Ω/K) →* (ZMod m)ˣ) : Prop :=
  ∀ (g : Gal(Ω/K)) (x : Ω), x^m = 1 → g x = x^(ε g).val.val

theorem acts_high (r : ℕ) : ActsOnRoots (cycloDigits K Ω p r) := by
  intro g x h
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let : CharZero Ω := Algebra.charZero_of_charZero K _
  let : ∀ k, HasEnoughRootsOfUnity Ω (p^k) := fun _ => inferInstance
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Gal(Ω/K) Ω g) x h

theorem acts_low : ActsOnRoots (lowCharacter K Ω p) := by
  intro g x h
  let a := (cycloDigits K Ω p 1 g).val
  have e : (lowCharacter K Ω p g).val = (a.val : ZMod p) :=
    (low_comp (p := p) (1 : Gal(Ω/K) →* GL Unit (ZMod p)) 1 le_rfl g).symm.trans
      (ZMod.cast_eq_val a)
  have t : a.val < p := by simpa only [pow_one] using ZMod.val_lt a
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt t]
  exact acts_high 1 g x (by rw [pow_one]; exact h)

omit [NeZero m] in
theorem acts_local (act : ActsOnRoots ε) (hz : IsPrimitiveRoot ζ m)
    (v : FinPlace K) (i : FinEmbedding Ω v) (g : FinGroup v) :
    g (origin v i ζ) = (origin v i ζ)^(ε (atFin i g)).val.val := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let j : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  have e := act (atFin i g) (j ζ) (by rw [← map_pow,hz.pow_eq_one,map_one])
  have h := congrArg i e
  rw [atFin,GroundTheory.ProfCoh.decompHom_apply,map_pow] at h
  exact h

#print axioms acts_local
#print axioms acts_low
end NewProof.Moving.Number
