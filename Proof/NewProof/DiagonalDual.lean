module

public import NewProof.DiagonalPerfect

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Transport of cocycles on the Tate dual

The source cocycle takes values in the full additive dual of trace-zero
matrices. The cyclotomic character takes values in prime-field units.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries

variable {k n J S : Type*} [Field k] [Group J] [Fintype n] [DecidableEq n] [CommRing S]
    {p w : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

def slScale (c : S) (D : sl n S) : sl n S :=
  ⟨c • D.val, by change (c • D.val).trace = 0; rw [trace_smul,sl_trace,smul_zero]⟩

def slConj (a : GL n S) (D : sl n S) : sl n S :=
  ⟨ad a D.val, (trace_ad a _).trans (sl_trace D)⟩

abbrev Dual (n S : Type*) [Fintype n] [CommRing S] (p : ℕ) := sl n S →+ ZMod p

def DualCrossed (P : J →* GL n S) (χ : J →* (ZMod p)ˣ) (η : J → Dual n S p) : Prop :=
  ∀ x y D, η (x*y) D = η x D + (χ x).val * η y (slConj (P x)⁻¹ D)

def DualKilled (P : J →* GL n S) (χ : J →* (ZMod p)ˣ) (η : J → Dual n S p) (c : S) : Prop :=
  ∃ B : Dual n S p, ∀ x D, η x (slScale c D) = (χ x).val * B (slConj (P x)⁻¹ D) - B D

def liftTwist (S : Type*) [CommRing S] [Algebra (ZMod p) S] (χ : J →* (ZMod p)ˣ) :
    J →* Sˣ := (Units.map (algebraMap (ZMod p) S).toMonoidHom).comp χ

variable {P : J →* GL n (Level k w)} {χ : J →* (ZMod p)ˣ}
    {η : J → Dual n (Level k w) p} {f : J → Matrix n n (Level k w)}

omit [DecidableEq n] in
theorem encode_scalar (hw : 0 < w) (Y : Matrix n n (Level k w)) (c : Level k w)
    (D : sl n (Level k w)) :
    encode p hw (c • Y) D = encode p hw Y (slScale c D) := by
  rw [encode_apply, encode_apply, Matrix.mul_smul]
  change _ = topTrace k p hw ((c • D.val) * Y).trace
  rw [Matrix.smul_mul]

theorem encode_conjugate (hw : 0 < w) (a : GL n (Level k w))
    (Y : Matrix n n (Level k w)) (D : sl n (Level k w)) :
    encode p hw (ad a Y) D = encode p hw Y (slConj a⁻¹ D) := by
  rw [encode_apply, trace_adjoint]
  rfl

theorem encode_twist (hw : 0 < w) (x : J) (Y : Matrix n n (Level k w))
    (D : sl n (Level k w)) :
    encode p hw (twist P (liftTwist (Level k w) χ) x Y) D =
      (χ x).val * encode p hw Y (slConj (P x)⁻¹ D) := by
  rw [← encode_conjugate,twist]
  change encode p hw ((algebraMap (ZMod p) (Level k w)) (χ x).val • ad (P x) Y) D = _
  rw [IsScalarTower.algebraMap_smul]
  have h := map_smul ((encode (k := k) (n := n) p hw).toZModLinearMap p)
    (χ x).val (ad (P x) Y)
  exact DFunLike.congr_fun h D

variable [Finite k]

theorem DualCrossed.represent (hη : DualCrossed P χ η) (i₀ : n) (hw : 0 < w) :
    ∃ f : J → Matrix n n (Level k w), (∀ x, encode p hw (f x) = η x) ∧
      Twisted P (liftTwist (Level k w) χ) f := by
  choose f hf using (fun x : J => encode_surjective i₀ hw (η x))
  refine ⟨f,hf,fun x y => (encode_eq_iff (p := p) hw _ _).mp ?_⟩
  rw [hf,map_add,hf]
  apply AddMonoidHom.ext
  intro D
  rw [AddMonoidHom.add_apply, encode_twist, hf, hη]

theorem transport_boundary (hw : 0 < w) (he : ∀ x, encode p hw (f x) = η x)
    (c : Level k w) (h : ∃ Y, ∀ g, Congr (c • f g)
      (twBoundary P (liftTwist (Level k w) χ) Y g)) :
    DualKilled P χ η c := by
  obtain ⟨Y,hY⟩ := h
  refine ⟨encode p hw Y, fun g D => ?_⟩
  rw [← he, ← encode_scalar, (encode_eq_iff (p := p) hw _ _).mpr (hY g),
    twBoundary, map_sub, AddMonoidHom.sub_apply, encode_twist]

#print axioms DualCrossed.represent
#print axioms transport_boundary
end NewProof.Diagonal
