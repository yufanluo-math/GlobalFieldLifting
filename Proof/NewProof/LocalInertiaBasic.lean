module

public import NewProof.LocalLargeTuple
public import NewProof.SelmerConjugation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Tangents for fixed inertia. A vector has a simultaneous infinitesimal
conjugation on inertia and a traceless centralizer displacement left
over on Frobenius. We keep the full inertia tuple. -/
noncomputable section
namespace NewProof.Local.Inertia
open Matrix NewProof.Local.Frame

variable {R ι β : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : β → GL ι R} {X : GL ι R}
local notation "M" => Matrix ι ι R

def delta (X : GL ι R) : M →ₗ[R] M := LinearMap.id - (act X).toLinearMap

theorem delta_apply (X : GL ι R) (B : M) : delta X B = B - act X B := rfl

theorem delta_trace (X : GL ι R) (B : M) : (delta X B).trace = 0 := by
  rw [delta_apply,trace_sub,act_trace,sub_self]

theorem act_comp (X Y : GL ι R) (B : M) : act (X*Y) B = act X (act Y B) := by
  change (X*Y).val * B * (X*Y)⁻¹.val = X.val * (Y.val * B * Y⁻¹.val) * X⁻¹.val
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

theorem act_iff_commute (X : GL ι R) (B : M) : B = act X B ↔ Commute B X.val := by
  change B = X.val * B * X⁻¹.val ↔ B * X.val = X.val * B
  constructor
  · intro h
    have he := congrArg (· * X.val) h
    rwa [mul_assoc (X.val * B), Units.inv_mul, mul_one] at he
  · intro he
    rw [← he,mul_assoc,Units.mul_inv,mul_one]

def boundary (A : β → GL ι R) : M →ₗ[R] Cochain β ι R := LinearMap.pi fun i => delta (A i)

def central (A : β → GL ι R) := (boundary A).ker

theorem mem_central {B : M} : B ∈ central A ↔ ∀ i, B = act (A i) B := by
  change boundary A B = 0 ↔ _
  exact ⟨fun h i => sub_eq_zero.mp (congrFun h i),fun h => funext fun i => sub_eq_zero.mpr (h i)⟩

def centralTrace (A : β → GL ι R) : central A →ₗ[R] R :=
  (Matrix.traceLinearMap ι R R).comp (central A).subtype

def traceless (A : β → GL ι R) : Submodule R M :=
  (centralTrace A).ker.map (central A).subtype

theorem mem_traceless {B : M} : B ∈ traceless A ↔ B ∈ central A ∧ B.trace = 0 := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.property,hb⟩
  · rintro ⟨ha,ht⟩
    exact ⟨⟨B,ha⟩,ht,rfl⟩

def Normalizes (A : β → GL ι R) (X : GL ι R) : Prop :=
  ∀ i, ∃ k, X⁻¹ * A i * X = A k

theorem Normalizes.traceless_delta (h : Normalizes A X) {B : M} (hb : B ∈ central A) :
    delta X B ∈ traceless A := by
  refine mem_traceless.mpr ⟨?_,delta_trace _ _⟩
  rw [delta_apply]
  apply (central A).sub_mem hb
  apply mem_central.mpr
  intro i
  obtain ⟨k,hk⟩ := h i
  have he := congrArg (act X) (mem_central.mp hb k)
  rw [← hk, ← act_comp, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,act_comp] at he
  exact he

theorem traceless_saturated [IsDomain R] {B : M} {q : R} (hq : q ≠ 0)
    (ht : q • B ∈ traceless A) : B ∈ traceless A := by
  obtain ⟨hc,he⟩ := mem_traceless.mp ht
  rw [trace_smul,smul_eq_mul] at he
  refine mem_traceless.mpr ⟨mem_central.mpr ?_,(mul_eq_zero.mp he).resolve_left hq⟩
  intro i
  exact smul_right_injective M hq ((mem_central.mp hc i).trans (map_smul (act _) _ _))

def tangentMap (A : β → GL ι R) (X : GL ι R) :
    (M × traceless A) →ₗ[R] Cochain (Option β) ι R where
  toFun y
    | none => delta X y.1 + y.2.val
    | some i => delta (A i) y.1
  map_add' := by
    intro y z
    funext i
    cases i with
    | none =>
      change delta X (y.1+z.1) + (y.2.val+z.2.val) = _
      rw [map_add,add_add_add_comm]
      rfl
    | some i => exact map_add (delta (A i)) _ _
  map_smul' := by
    intro a y
    funext i
    cases i with
    | none =>
      change delta X (a • y.1) + a • y.2.val = a • (delta X y.1 + y.2.val)
      rw [map_smul,smul_add]
    | some i => exact map_smul (delta (A i)) _ _

def raw (A : β → GL ι R) (X : GL ι R) := (tangentMap A X).range

def allowed (π : R) (A : β → GL ι R) (X : GL ι R) := sat π (raw A X)

theorem mem_raw {z : Cochain (Option β) ι R} :
    z ∈ raw A X ↔ ∃ B : M, (∀ i, z (some i) = delta (A i) B) ∧
      z none - delta X B ∈ traceless A := by
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨y.1,fun _ => rfl,?_⟩
    change delta X y.1 + y.2.val - delta X y.1 ∈ traceless A
    rw [add_sub_cancel_left]
    exact y.2.property
  · rintro ⟨B,hb,ht⟩
    refine ⟨(B,⟨_,ht⟩),?_⟩
    funext i
    cases i with
    | none => exact add_sub_cancel _ _
    | some i => exact (hb i).symm

end NewProof.Local.Inertia
