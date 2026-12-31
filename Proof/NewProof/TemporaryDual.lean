module

public import NewProof.TemporaryCoefficients
public import NewProof.TemporaryPairing
public import NewProof.DiagonalDual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Transport between the two literal coefficient models

The additive dual of the trace-zero subgroup used in §7 sees the exact
prime-field dual of the kernel in §5.1. All changes of scalar coordinates,
the twisted action and the shortened scalar are compared on elements.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia Diagonal
variable {R S ι G J Γ : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    [Group G] [Group J] [Group Γ] {I : Ideal R} {p w : ℕ}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {D : G →* J}
    {Q : Γ →* GL ι (trunc I w)} {P : J →* GL ι S} {ν : J →* (ZMod p)ˣ}

def toSL (e : trunc I w →+* S) : T ι I w →+ sl ι S where
  toFun v := ⟨e.mapMatrix v.val,by
    change (e.mapMatrix v.val).trace = 0
    rw [RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,show v.val.trace = 0 from v.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero e.mapMatrix)
  map_add' _ _ := Subtype.ext (map_add e.mapMatrix _ _)

def fromSL (e : S →+* trunc I w) : sl ι S →+ T ι I w where
  toFun v := ⟨e.mapMatrix v.val,by
    change (e.mapMatrix v.val).trace = 0
    rw [RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,sl_trace,map_zero]⟩
  map_zero' := Subtype.ext (map_zero e.mapMatrix)
  map_add' _ _ := Subtype.ext (map_add e.mapMatrix _ _)

theorem from_to (e : trunc I w ≃+* S) (v : T ι I w) :
    fromSL e.symm.toRingHom (toSL e.toRingHom v) = v :=
  Subtype.ext (Matrix.ext fun _ _ => e.symm_apply_apply _)

theorem from_diag (e : S →+* trunc I w) {d : sl ι S}
    (hd : ∀ i j, i ≠ j → d.val i j = 0) (i j : ι) (h : i ≠ j) :
    (fromSL e d).val i j = 0 := by
  change e (d.val i j) = 0
  rw [hd i j h,map_zero]

theorem from_conj (e : S →+* trunc I w) (A : GL ι S) (d : sl ι S) :
    fromSL e (slConj A d) =
      traceZeroConjugation (GeneralLinearGroup.map e A) (fromSL e d) := by
  apply Subtype.ext
  change e.mapMatrix (A.val*d.val*A⁻¹.val) =
    (GeneralLinearGroup.map e A).val * (e.mapMatrix d.val) * (GeneralLinearGroup.map e A)⁻¹.val
  rw [map_mul,map_mul,← map_inv]
  rfl

theorem to_conj (e : trunc I w →+* S) (A : GL ι (trunc I w)) (v : T ι I w) :
    toSL e (traceZeroConjugation A v) = slConj (GeneralLinearGroup.map e A) (toSL e v) := by
  apply Subtype.ext
  change e.mapMatrix (A.val*v.val*A⁻¹.val) =
    (GeneralLinearGroup.map e A).val * (e.mapMatrix v.val) * (GeneralLinearGroup.map e A)⁻¹.val
  rw [map_mul,map_mul,← map_inv]
  rfl

theorem to_scale (e : trunc I w →+* S) (c : trunc I w) (v : T ι I w) :
    toSL e (c • v) = slScale (e c) (toSL e v) :=
  Subtype.ext (Matrix.ext fun _ _ => map_mul e _ _)

theorem cancel_GL (e : trunc I w ≃+* S) (A : GL ι (trunc I w)) :
    GeneralLinearGroup.map e.symm.toRingHom (GeneralLinearGroup.map e.toRingHom A) = A :=
  GeneralLinearGroup.ext fun _ _ => e.symm_apply_apply _

variable [Fact p.Prime] [Module (ZMod p) (T ι I w)]
local notation "Vd" => (T ι I w →ₗ[ZMod p] ZMod p)

theorem dual_descend (e : trunc I w ≃+* S) (hD : Function.Surjective D)
    (hQ : ∀ x, P (D x) = GeneralLinearGroup.map e.toRingHom (Q (σ x)))
    (hχ : ∀ x, ν (D x) = χ (σ x))
    (ψ : G → Vd)
    (hc : ∀ x y v, ψ (x*y) v = ψ x v + (χ (σ x)).val * ψ y (action p Q (σ x)⁻¹ v))
    (hf : Inflated D ψ) :
    ∃ η : J → Dual ι S p, DualCrossed P ν η ∧
      ∀ x d, η (D x) d = ψ x (fromSL e.symm.toRingHom d) := by
  obtain ⟨f,hf⟩ := hf
  let η := fun j => (f j).toAddMonoidHom.comp (fromSL (ι:=ι) e.symm.toRingHom)
  have he (x d) : η (D x) d = ψ x (fromSL e.symm.toRingHom d) := by rw [hf]; rfl
  refine ⟨η,?_,he⟩
  intro x y d
  obtain ⟨x,rfl⟩ := hD x
  obtain ⟨y,rfl⟩ := hD y
  rw [← map_mul,he,he,he,hχ,hQ,from_conj,← map_inv,← map_inv,cancel_GL,hc]
  rfl

theorem dual_killed (e : trunc I w ≃+* S)
    (hQ : ∀ x, P (D x) = GeneralLinearGroup.map e.toRingHom (Q (σ x)))
    (hχ : ∀ x, ν (D x) = χ (σ x))
    (ψ : G → Vd) {η : J → Dual ι S p}
    (he : ∀ x d, η (D x) d = ψ x (fromSL e.symm.toRingHom d))
    (c : trunc I w) (hk : DualKilled P ν η (e c)) :
    Killed σ (action p Q) χ (fun v => c • v) ψ := by
  obtain ⟨f,hf⟩ := hk
  refine ⟨(f.comp (toSL e.toRingHom)).toZModLinearMap p,fun x v => ?_⟩
  have hx := hf (D x) (toSL e.toRingHom v)
  rw [show e c = e.toRingHom c from rfl,← to_scale e.toRingHom c v,he,from_to,hχ,hQ,← map_inv,← to_conj,← map_inv] at hx
  exact hx

#print axioms dual_descend
#print axioms dual_killed
end NewProof.Temporary
end
