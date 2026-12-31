module

public import NewProof.SelmerRootSequence
public import NewProof.MovingNumberRoots

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Ordinary multiplicative cocycles in local algebraic closures

The root coordinates send the actual scalar cups to continuous
two-cocycles and the scalar coboundaries to multiplicative ones.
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

open NewProof.Moving.Number
variable (r : RootSequence Ω p)


abbrev autUnit (v : Place K) (g : GroupAt v) : (ClosureAt v)ˣ →* (ClosureAt v)ˣ :=
  Units.map (autAt v g).toMonoidHom

omit [IsAlgClosure K Ω] in
lemma encode_embed (v : Place K) (j : ℕ) (a : ZMod (p^j)) :
    encode u l r v (embed (p^j) a) =
    (roots ((r.primitive j).map_of_injective (embeddingAt u l v).injective) a).toMul := by
  apply Units.ext
  change embeddingAt u l v (rootCoordinate p r.val (embed (p^j) a)) = _
  rw [rootCoordinate_embed r.val r.primitive r.step,roots_val,map_pow]
  rfl

omit [IsAlgClosure K Ω] in
lemma encode_zero (v : Place K) : encode u l r v 0 = 1 := by
  rw [← map_zero (embed (p^0)),encode_embed u l r v 0,map_zero]
  rfl

omit [IsAlgClosure K Ω] in
lemma encode_add (v : Place K) (j : ℕ) {x y : RationalCircle}
    (hx : p^j • x = 0) (hy : p^j • y = 0) :
    encode u l r v (x+y) = encode u l r v x * encode u l r v y := by
  apply Units.ext
  change embeddingAt u l v (rootCoordinate p r.val (x+y)) = _
  rw [rootCoordinate_add r.val r.primitive r.step j hx hy,map_mul]
  rfl

omit [IsAlgClosure K Ω] in
lemma encode_sub (v : Place K) (j : ℕ) {x y : RationalCircle}
    (hx : p^j • x = 0) (hy : p^j • y = 0) :
    encode u l r v (x-y) = encode u l r v x / encode u l r v y := by
  rw [div_eq_mul_inv,eq_mul_inv_iff_mul_eq]
  rw [← encode_add u l r v j (show p^j • (x-y) = 0 by rw [smul_sub,hx,hy,sub_zero]) hy,
    sub_add_cancel]

lemma encode_twist (v : Place K) (g : GroupAt v) (j : ℕ) {x : RationalCircle}
    (hx : p^j • x = 0) :
    encode u l r v (cycloRep j (twist u l p v g) • x) = autUnit v g (encode u l r v x) :=
  Units.ext (encode_action u l r v g j hx).symm

lemma encode_boundary (v : Place K) (j : ℕ) (a : GroupAt v → RationalCircle)
    (ha : ∀ x, p^j • a x = 0) (g h : GroupAt v) :
    encode u l r v (cycloRep j (twist u l p v g) • a h - a (g*h) + a g) =
      autUnit v g (encode u l r v (a h)) / encode u l r v (a (g*h)) * encode u l r v (a g) := by
  have he : p^j • (cycloRep j (twist u l p v g) • a h) = 0 := by rw [smul_comm,ha,smul_zero]
  rw [encode_add u l r v j (by rw [smul_sub,he,ha,sub_zero]) (ha g),
    encode_sub u l r v j he (ha (g*h)),encode_twist u l r v g j (ha h)]

lemma encode_cup (v : Place K) {j : ℕ} {T D : Action R (GroupAt v)}
    (e : FiniteDual T D (twist u l p v) j) (x : T.cycles) (y : D.cycles) :
    let a := fun g h => encode u l r v (cup e x y g h)
    IsLocallyConstant (Function.uncurry a) ∧ ∀ g h k,
      a g h * a (g*h) k = autUnit v g (a h k) * a g (h*k) := by
  refine ⟨(cup_lc e x y).comp (encode u l r v),?_⟩
  intro g h k
  have ht : p^j • (cycloRep j (twist u l p v g) • cup e x y h k) = 0 := by
    rw [smul_comm,cup_killed,smul_zero]
  dsimp only
  rw [← encode_add u l r v j (cup_killed e x y g h) (cup_killed e x y (g*h) k),
    cup_closed,encode_add u l r v j ht (cup_killed e x y g (h*k)),
    encode_twist u l r v g j (cup_killed e x y h k)]

#print axioms encode_boundary
#print axioms encode_cup
end NewProof.Selmer.Number
