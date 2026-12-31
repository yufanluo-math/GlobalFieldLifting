module

public import NewProof.DiagonalTrace
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Perfect trace pairing with the additive dual of trace-zero matrices

First identify all additive functionals on all matrices via finite
dimensional duality over the prime field. A projection subtracting a
single matrix entry splits the trace in all characteristics.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries

abbrev sl (n S : Type*) [Fintype n] [CommRing S] := (traceAddMonoidHom n S).ker

variable {k n S : Type*} [Field k] [Fintype n] [DecidableEq n] [CommRing S]
  {p w : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

omit [DecidableEq n] in
theorem sl_trace (D : sl n S) : D.val.trace = 0 := D.prop

def slProjection (i₀ : n) : Matrix n n S →+ sl n S :=
  ((AddMonoidHom.id (Matrix n n S)) -
    (singleAddMonoidHom i₀ i₀).comp (traceAddMonoidHom n S)).codRestrict (sl n S)
      (by intro D; change (D - single i₀ i₀ D.trace).trace = 0; simp)

theorem slProjection_id (i₀ : n) (D : sl n S) : slProjection i₀ D.val = D := by
  apply Subtype.ext
  change D.val - single i₀ i₀ D.val.trace = D.val
  simp [sl_trace]

def matrixPair (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (hw : 0 < w)
    (Y : Matrix n n (Level k w)) : Matrix n n (Level k w) →+ ZMod p :=
  AddMonoidHom.mk' (fun D => topTrace k p hw (D * Y).trace)
    (by intro A B; rw [Matrix.add_mul,trace_add,map_add])

def encode (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (hw : 0 < w) :
    Matrix n n (Level k w) →+ (sl n (Level k w) →+ ZMod p) :=
  AddMonoidHom.mk' (fun Y => (matrixPair p hw Y).comp (sl n _).subtype) (by
    intro A B
    apply AddMonoidHom.ext
    intro D
    change topTrace k p hw (D.val * (A+B)).trace = _ + _
    rw [Matrix.mul_add,trace_add,map_add]
    rfl)

omit [DecidableEq n] in
theorem encode_apply (hw : 0 < w) (Y : Matrix n n (Level k w)) (D : sl n (Level k w)) :
    encode p hw Y D = topTrace k p hw (D.val * Y).trace := rfl

theorem trace_ad (a : GL n S) (D : Matrix n n S) : (ad a D).trace = D.trace := by
  rw [ad, trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem trace_adjoint (a : GL n S) (U V : Matrix n n S) :
    (U * ad a V).trace = (ad a⁻¹ U * V).trace := by
  simp only [ad, inv_inv]
  rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

variable [Finite k]

theorem encode_eq_iff (hw : 0 < w) (Y Z : Matrix n n (Level k w)) :
    encode p hw Y = encode p hw Z ↔ Congr Y Z := by
  constructor
  · intro h
    have h₀ : encode p hw (Y-Z) = 0 := by rw [map_sub,h,sub_self]
    have ht : Congr (Y-Z) 0 :=
      scalar_of_annihilator (p := p) (hw := hw) fun D hd =>
        DFunLike.congr_fun h₀ (⟨D,hd⟩ : sl n _)
    simpa using ht.add (Congr.refl Z)
  · rintro ⟨c,rfl⟩
    ext D
    rw [encode_apply, encode_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      trace_add, trace_smul, sl_trace, smul_zero, add_zero]

theorem matrix_perfect (hw : 0 < w) (g : Matrix n n (Level k w) →+ ZMod p) :
    ∃ Y : Matrix n n (Level k w), matrixPair p hw Y = g := by
  let M := Matrix n n (Level k w)
  let : Finite (Level k w) := finite_truncation w
  let E : M →ₗ[ZMod p] Module.Dual (ZMod p) M :=
    AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk'
      (fun Y => AddMonoidHom.toZModLinearMap p (matrixPair p hw Y)) (by
        intro A B
        apply LinearMap.ext
        intro D
        change topTrace k p hw (D * (A+B)).trace = _ + _
        rw [Matrix.mul_add,trace_add,map_add]
        rfl))
  have hi : Function.Injective E := by
    intro Y Z h
    have h₀ : E (Y-Z) = 0 := by rw [map_sub,h,sub_self]
    apply sub_eq_zero.mp
    apply Matrix.ext
    intro i j
    change (Y-Z) i j = 0
    apply topTrace_separates (p := p) hw
    intro a
    have ht : topTrace k p hw (single j i a * (Y-Z)).trace = 0 :=
      DFunLike.congr_fun h₀ (single j i a)
    rwa [trace_single_mul, smul_eq_mul] at ht
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := E) Subspace.dual_finrank_eq.symm).mp hi
  obtain ⟨Y,hY⟩ := hs (g.toZModLinearMap p)
  exact ⟨Y,AddMonoidHom.ext fun x => DFunLike.congr_fun hY x⟩

theorem encode_surjective (i₀ : n) (hw : 0 < w) :
    Function.Surjective (encode (k := k) (n := n) p hw) := by
  intro g
  obtain ⟨Y,hY⟩ := matrix_perfect hw (g.comp (slProjection i₀))
  refine ⟨Y, AddMonoidHom.ext fun D => ?_⟩
  change matrixPair p hw Y D.val = g D
  rw [hY, AddMonoidHom.comp_apply, slProjection_id]

#print axioms encode_eq_iff
#print axioms encode_surjective
end NewProof.Diagonal
