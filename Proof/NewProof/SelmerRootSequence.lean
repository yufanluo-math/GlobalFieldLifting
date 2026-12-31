module

public import NewProof.SelmerRootCoordinate
public import NewProof.SelmerRootEmbeddings

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One p-power root sequence at every completion

The cochain values for the invariant map are actual units in the
algebraic closure of the local field. They are independent of the
exponent used to encode the scalar.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField NewProof.Local Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 65000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S₀ S : Finset (Place K)}
  (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)

open GroundTheory.ProfCoh


structure RootSequence (Ω : Type) [Field Ω] (p : ℕ) where
  val : ℕ → Ω
  primitive : ∀ j, IsPrimitiveRoot (val j) (p^j)
  step : ∀ j, val (j+1)^p = val j

namespace RootSequence
variable (r : RootSequence Ω p)

abbrev read (x : RationalCircle) := rootCoordinate p r.val x

omit [NumberField K] [IsAlgClosure K Ω] in
lemma read_ne (x : RationalCircle) : r.read x ≠ 0 := by
  classical
  unfold read rootCoordinate
  split
  · exact pow_ne_zero _ ((r.primitive _).ne_zero (NeZero.ne _))
  · exact one_ne_zero

lemma read_action (g : Gal(Ω/K)) (j : ℕ) {x : RationalCircle} (h : p^j • x = 0) :
    g (r.read x) = r.read (cycloRep j (cyclotomic K Ω p g) • x) := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let : CharZero Ω := Algebra.charZero_of_charZero K _
  let : ∀ k, HasEnoughRootsOfUnity Ω (p^k) := fun _ => inferInstance
  rw [read,read,rootCoordinate_scale r.val r.primitive r.step j _ h]
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Gal(Ω/K) Ω g) (r.read x)
    (rootCoordinate_killed r.val r.primitive r.step j h)

end RootSequence

def ClosureAt : Place K → Type
  | .inl v => AlgebraicClosure (v.adicCompletion K)
  | .inr w => AlgebraicClosure w.Completion

instance : ∀ v : Place K, Field (ClosureAt v)
  | .inl v => inferInstanceAs (Field (AlgebraicClosure (v.adicCompletion K)))
  | .inr w => inferInstanceAs (Field (AlgebraicClosure w.Completion))

instance : ∀ v : Place K, Algebra K (ClosureAt v)
  | .inl v => inferInstanceAs (Algebra K (AlgebraicClosure (v.adicCompletion K)))
  | .inr w => inferInstanceAs (Algebra K (AlgebraicClosure w.Completion))

def embeddingAt : ∀ v : Place K, Ω →ₐ[K] ClosureAt v
  | .inl v => u v
  | .inr w => l w

def autAt : ∀ v : Place K, GroupAt v → (ClosureAt v ≃+* ClosureAt v)
  | .inl _,g => g.toRingEquiv
  | .inr _,g => g.toRingEquiv

lemma embeddingAt_act (v : Place K) (g : GroupAt v) (z : Ω) :
    autAt v g (embeddingAt u l v z) = embeddingAt u l v (((places u l).loc v g) z) := by
  cases v with
  | inl v => exact (decompHom_apply (u v) g z).symm
  | inr w => exact (decompHom_apply (l w) g z).symm

variable (r : RootSequence Ω p)

def encode (v : Place K) (x : RationalCircle) : (ClosureAt v)ˣ :=
  Units.mk0 (embeddingAt u l v (r.read x)) ((map_ne_zero _).mpr (r.read_ne _))

omit [IsAlgClosure K Ω] in
lemma encode_shift (f : Place K → Gal(Ω/K)) (v : Place K) (x : RationalCircle) :
    (encode (shiftedFin u f) (shiftedInf l f) r v x).val =
      embeddingAt u l v (((f v)⁻¹) (r.read x)) := by
  cases v <;> rfl

lemma encode_action (v : Place K) (g : GroupAt v) (j : ℕ) {x : RationalCircle} (h : p^j • x = 0) :
    autAt v g (encode u l r v x).val =
      (encode u l r v (cycloRep j (twist u l p v g) • x)).val := by
  change autAt v g (embeddingAt u l v (r.read x)) = _
  rw [embeddingAt_act,r.read_action _ j h]
  rfl

#print axioms RootSequence.read_action
#print axioms encode_shift
#print axioms encode_action
end NewProof.Selmer.Number
