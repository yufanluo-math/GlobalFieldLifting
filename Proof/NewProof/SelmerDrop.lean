module

public import NewProof.SelmerLength
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The direct one-prime inequality

The old and the new dual groups are submodules in one common ambient space.
The two pairings below may take values in an additive group, with no scalar
action on that group. The trace duality used in the gain estimate is a
balanced additive duality on the rank-one coefficient ring.
-/

noncomputable section
namespace NewProof.Selmer
open LinearMap IsDiscreteValuationRing

variable {R : Type*} [CommRing R]

/-- The length-W coefficient ring. -/
abbrev Coeff (π : R) (W : ℕ) := R ⧸ (Ideal.span {π} ^ W : Ideal R)

section Dvr

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R} {W : ℕ}

lemma len_coeff (hπ : Irreducible π) (m : ℕ) :
    len R (Coeff π m) = m := by
  unfold len Coeff
  rw [← hπ.maximalIdeal_eq, length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

/-- The image and kernel of multiplication are computed from the reduction
map. In particular, the annihilator bound includes u = 0. -/
lemma coeff_lengths [Finite (Coeff π W)] (hπ : Irreducible π) {u : ℕ} (hu : u ≤ W) :
    len R (layer π u (⊤ : Submodule R (Coeff π W))) = W - u ∧
    len R (LinearMap.lsmul R (Coeff π W) (π ^ u)).ker = u := by
  let hle : (Ideal.span {π} : Ideal R) ^ W ≤ Ideal.span {π} ^ u := Ideal.pow_le_pow_right hu
  let red : Coeff π W →ₗ[R] Coeff π u := Submodule.factor hle
  have hs : Function.Surjective red := Submodule.factor_surjective hle
  have : Finite (Coeff π u) := Finite.of_surjective red hs
  let mul := LinearMap.lsmul R (Coeff π W) (π ^ u)
  have eq : red.ker = mul.range := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ a = 0 ↔ ∃ y, mul y = Ideal.Quotient.mk _ a
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨Ideal.Quotient.mk _ b, ?_⟩
      exact (map_smul ((Ideal.span {π} : Ideal R) ^ W).mkQ (π ^ u) b).symm
    · rintro ⟨y, hy⟩
      have hy' := congrArg red hy
      have hmul : red (mul y) = 0 := by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have he : mul (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (π ^ u * b) :=
          (map_smul ((Ideal.span {π} : Ideal R) ^ W).mkQ (π ^ u) b).symm
        rw [he]
        change Ideal.Quotient.mk ((Ideal.span {π} : Ideal R) ^ u) (π ^ u * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      have hz := hy'.symm.trans hmul
      change Ideal.Quotient.mk ((Ideal.span {π} : Ideal R) ^ u) a = 0 at hz
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  have hred := len_ker_range red
  have hmul := len_ker_range mul
  have top : len R (⊤ : Submodule R (Coeff π u)) = u := by
    unfold len
    rw [Module.length_top]
    exact len_coeff hπ u
  rw [LinearMap.range_eq_top.mpr hs, top, eq, len_coeff hπ] at hred
  rw [len_coeff hπ] at hmul
  unfold layer
  rw [Submodule.map_top]
  change len R mul.range = W - u ∧ len R mul.ker = u
  omega

end Dvr

section Dual

variable {A X Q : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup X] [Module R X] [AddCommGroup Q]

/-- Trace duality identifies an additive pairing against the rank-one
coefficient with a linear map into the coefficient. -/
lemma linearize_pairing (trace : A ≃+ (A →+ Q))
    (balanced : ∀ (r : R) a b, trace (r • a) b = trace a (r • b))
    (P : X →+ A →+ Q)
    (adj : ∀ (r : R) x a, P (r • x) a = P x (r • a)) :
    ∃ f : X →ₗ[R] A, ∀ x a, trace (f x) a = P x a := by
  let g := trace.symm.toAddMonoidHom.comp P
  have hg (x : X) : trace (g x) = P x := trace.apply_symm_apply _
  have lin : ∀ r : R, ∀ x, g (r • x) = r • g x := by
    intro r x
    apply trace.injective
    ext a
    rw [hg, adj, balanced, hg]
  exact ⟨{ g with map_smul' := lin }, fun x a => DFunLike.congr_fun (hg x) a⟩

end Dual

section Local

variable {A T X Y Q : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup T] [Module R T] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Q]

/-- The two local tests are the pairings on the Frobenius and inertia
summands. The retained conditions may themselves cut out any submodule.
The scalar pairing is written with its dual argument first. -/
structure LocalTests (R A T Y Q : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup T] [Module R T]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Q] where
  retained : Submodule R Y
  old : Submodule R Y
  fresh : Submodule R Y
  alpha : T →ₗ[R] A
  root : A →ₗ[R] T
  split : A →ₗ[R] T
  rightInverse : ∀ a, alpha (split a) = a
  frob : Y →+ T →+ Q
  inertia : Y →+ T →+ Q
  balanced : ∀ (r : R) y t, frob (r • y) t = frob y (r • t)
  old_iff : ∀ y, y ∈ old ↔ y ∈ retained ∧ ∀ t, frob y t = 0
  fresh_iff : ∀ y, y ∈ fresh ↔ y ∈ retained ∧
    (∀ t, alpha t = 0 → frob y t = 0) ∧ (∀ a, inertia y (root a) = 0)
  eval : Y →ₗ[R] A
  scalarPair : A × A →+ (A × A →+ Q)
  scalar_non_degenerate : Function.Injective scalarPair
  along_root : ∀ y ∈ old, ∀ a b,
    scalarPair (eval y, 0) (a,b) = frob y (root a) + inertia y (root b)

namespace LocalTests
variable (D : LocalTests R A T Y Q)

/-- The loss is read from dual Frobenius. Vanishing on inertia is
converted to vanishing of the pullback by nondegeneracy, using that
the old class is already orthogonal to the unramified summand. -/
lemma loss_kernel : D.old ⊓ D.eval.ker = D.old ⊓ D.fresh := by
  ext y
  change y ∈ D.old ∧ D.eval y = 0 ↔ y ∈ D.old ∧ y ∈ D.fresh
  constructor
  · rintro ⟨hy, hz⟩
    obtain ⟨keep, unram⟩ := (D.old_iff y).mp hy
    refine ⟨hy, (D.fresh_iff y).mpr ⟨keep, fun t _ => unram t, ?_⟩⟩
    intro b
    have h := D.along_root y hy 0 b
    rw [unram, zero_add, hz, show ((0,0) : A × A) = 0 from rfl, map_zero] at h
    exact h.symm
  · rintro ⟨hy, hn⟩
    have unram := ((D.old_iff y).mp hy).2
    have test := ((D.fresh_iff y).mp hn).2.2
    have hz : D.scalarPair (D.eval y, 0) = D.scalarPair 0 := by
      rw [map_zero]
      apply AddMonoidHom.ext
      rintro ⟨a,b⟩
      rw [D.along_root y hy, unram, test, zero_add]
      rfl
    exact ⟨hy, congrArg Prod.fst (D.scalar_non_degenerate hz)⟩

/-- New classes induce characters on the quotient of U by ker(alpha).
The character is represented by a scalar via trace duality. -/
lemma gain_character (trace : A ≃+ (A →+ Q))
    (bal : ∀ (r : R) a b, trace (r • a) b = trace a (r • b)) :
    ∃ f : Y →ₗ[R] A, (∀ y ∈ D.fresh, ∀ t, trace (f y) (D.alpha t) = D.frob y t) ∧
      D.fresh ⊓ f.ker = D.old ⊓ D.fresh := by
  let P : Y →+ A →+ Q := AddMonoidHom.mk'
    (fun y => (D.frob y).comp D.split.toAddMonoidHom) (by
      intro y z
      exact AddMonoidHom.ext fun a => DFunLike.congr_fun (map_add D.frob y z) (D.split a))
  have adj : ∀ (r : R) y a, P (r • y) a = P y (r • a) := by
    intro r y a
    change D.frob (r • y) (D.split a) = D.frob y (D.split (r • a))
    rw [D.balanced, map_smul D.split]
  obtain ⟨f, hf⟩ := linearize_pairing trace bal P adj
  have read : ∀ y ∈ D.fresh, ∀ t, trace (f y) (D.alpha t) = D.frob y t := by
    intro y hy t
    rw [hf]
    have h := ((D.fresh_iff y).mp hy).2.1 (D.split (D.alpha t) - t)
      (by rw [map_sub, D.rightInverse, sub_self])
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  refine ⟨f, read, ?_⟩
  ext y
  change y ∈ D.fresh ∧ f y = 0 ↔ y ∈ D.old ∧ y ∈ D.fresh
  constructor
  · rintro ⟨hy, hz⟩
    refine ⟨(D.old_iff y).mpr ⟨((D.fresh_iff y).mp hy).1, fun t => ?_⟩, hy⟩
    rw [← read y hy t, hz, map_zero]
    rfl
  · rintro ⟨hy, hn⟩
    refine ⟨hn, trace.injective ?_⟩
    rw [map_zero]
    apply AddMonoidHom.ext
    intro a
    rw [hf]
    exact ((D.old_iff y).mp hy).2 (D.split a)

/-- Reciprocity on old primal classes removes their entire localization
from the character above. We use every multiple in the evaluation image. -/
lemma gain_bound (π : R) (u : ℕ) (primal : Submodule R X) (loc : X →ₗ[R] T)
    (trace : A ≃+ (A →+ Q))
    (bal : ∀ (r : R) a b, trace (r • a) b = trace a (r • b))
    (himage : primal.map (D.alpha.comp loc) = layer π u ⊤)
    (reciprocity : ∀ x ∈ primal, ∀ y ∈ D.fresh, D.frob y (loc x) = 0) :
    ∃ f : Y →ₗ[R] A, D.fresh ⊓ f.ker = D.old ⊓ D.fresh ∧
      D.fresh.map f ≤ (LinearMap.lsmul R A (π ^ u)).ker := by
  obtain ⟨f, read, ker⟩ := D.gain_character trace bal
  refine ⟨f, ker, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change π ^ u • f y = 0
  apply trace.injective
  rw [map_zero]
  apply AddMonoidHom.ext
  intro b
  have mem : π ^ u • b ∈ primal.map (D.alpha.comp loc) := by
    rw [himage]
    exact ⟨b, Submodule.mem_top, rfl⟩
  obtain ⟨x, hx, he⟩ := mem
  change D.alpha (loc x) = π ^ u • b at he
  rw [bal, ← he, read y hy, reciprocity x hx y hy]
  rfl

end LocalTests
end Local

section Drop

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R} {W : ℕ}
  [Finite (Coeff π W)]
  {T X Y Q : Type*} [AddCommGroup T] [Module R T]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Finite Y]
  [AddCommGroup Q]

/-- Lemma 10.6. The losses and gains are computed at the intersection of
the two submodules, without an assumption comparing their orders. -/
theorem strict_drop (hπ : Irreducible π)
    (D : LocalTests R (Coeff π W) T Y Q)
    (trace : Coeff π W ≃+ (Coeff π W →+ Q))
    (bal : ∀ (r : R) a b, trace (r • a) b = trace a (r • b))
    (primal : Submodule R X) (loc : X →ₗ[R] T)
    (reciprocity : ∀ x ∈ primal, ∀ y ∈ D.fresh, D.frob y (loc x) = 0)
    {u v : ℕ} (small : u + v < W)
    (hu : primal.map (D.alpha.comp loc) = layer π u ⊤)
    (hv : D.old.map D.eval = layer π v ⊤) :
    len R D.fresh ≤ len R D.old - (W - u - v) ∧
    len R D.old - (W - u - v) < len R D.old ∧
    len R D.fresh + (W - u - v) ≤ len R D.old := by
  have old := len_inf_map D.old D.eval
  rw [D.loss_kernel, hv, (coeff_lengths (W := W) hπ (show v ≤ W by omega)).1] at old
  obtain ⟨f, ker, him⟩ := D.gain_bound π u primal loc trace bal hu reciprocity
  have fresh := len_inf_map D.fresh f
  rw [ker] at fresh
  have gain := ENat.toNat_le_toNat
    (Module.length_le_of_injective (Submodule.inclusion him)
      (Submodule.inclusion_injective him)) Module.length_ne_top
  change len R (D.fresh.map f) ≤ len R (LinearMap.lsmul R (Coeff π W) (π ^ u)).ker at gain
  rw [(coeff_lengths (W := W) hπ (show u ≤ W by omega)).2] at gain
  omega

end Drop

#print axioms coeff_lengths
#print axioms LocalTests.loss_kernel
#print axioms LocalTests.gain_bound
#print axioms strict_drop

end NewProof.Selmer
