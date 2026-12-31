module

public import NewProof.AuxTameAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Constancy of the tangent lattice after changing both readings

If the two generator matrices agree modulo π^(s+r), the tangent
readings agree modulo π^r. This argument applies as the inertia
coefficient tends to zero.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix LiftingAudit Local
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    {π y y' : R} {r s : ℕ} {i j : I} {h : i ≠ j} {x x' : I → Rˣ}
local notation "M" => Matrix I I R

theorem tangent_match (hπ : π ≠ 0)
    (hx : red π (s+r) (X x') = red π (s+r) (X x))
    (hy : red π (s+r) (Y h y') = red π (s+r) (Y h y))
    {z : Bool → M} (hz : z ∈ tangent (π^s) x h y) :
    ∃ w ∈ tangent (π^s) x' h y', modCochain π r w = modCochain π r z := by
  obtain ⟨ht,ha,U,b,hu,hu'⟩ := hz
  obtain ⟨A,he,hA⟩ := divided_cob hx U
  obtain ⟨B,hf,hB⟩ := divided_cob hy U
  have hd (a : I) : A a a = 0 := by
    have hh := congrArg (fun Z : M => Z a a) he.symm
    change π^s * A a a = cob (X x') U a a - cob (X x) U a a at hh
    rw [cob_X_diag,cob_X_diag,sub_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hπ)
  refine ⟨pair (z false + A) (z true + B),⟨?_,?_,U,b,?_,?_⟩,?_⟩
  · change (z false + A).trace = 0
    rw [trace_add,trace_zero_diag hd,ht,zero_add]
  · change alpha i j (z false + A) = 0
    rw [map_add,alpha_zero_diag hd,ha,zero_add]
  · intro a c hac
    change cob (X x') U a c = π^s * (z false + A) a c
    rw [sub_eq_iff_eq_add.mp he,Matrix.add_apply,hu a c hac,Matrix.smul_apply,
      Matrix.add_apply,mul_add,smul_eq_mul,add_comm]
  · change π^s • (z true + B) = _
    rw [smul_add,hu',← hf]; abel
  · funext t
    cases t
    · change readM π r (z false + A) = readM π r (z false)
      rw [map_add,hA,add_zero]
    · change readM π r (z true + B) = readM π r (z true)
      rw [map_add,hB,add_zero]

theorem tangent_constant (hπ : π ≠ 0)
    (hx : red π (s+r) (X x') = red π (s+r) (X x))
    (hy : red π (s+r) (Y h y') = red π (s+r) (Y h y)) :
    modCochain π r '' (tangent (π^s) x' h y' : Set (Bool → M)) =
      modCochain π r '' (tangent (π^s) x h y : Set (Bool → M)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact tangent_match hπ hx.symm hy.symm hz
  · rintro _ ⟨z,hz,rfl⟩
    exact tangent_match hπ hx hy hz

#print axioms tangent_constant
end NewProof.AuxTame
