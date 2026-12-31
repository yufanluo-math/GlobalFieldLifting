module

public import NewProof.DiagonalJoint

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Lifting the special subgroup across reduction

Lift entries first. Correcting one row preserves the reduction and makes
the determinant exactly one. All arguments work in arbitrary rank.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded IsLocalRing

variable {n R T : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing T]
    {π : R} {q : R →+* T}

theorem map_principalSL {A : GL n R} (hA : A ∈ principalSL π) :
    GeneralLinearGroup.map q A ∈ principalSL (q π) := by
  refine ⟨depth_map (by simp [Ideal.map_span]) hA.1, ?_⟩
  change GeneralLinearGroup.det _ = 1
  rw [GeneralLinearGroup.map_det, show GeneralLinearGroup.det A = 1 from hA.2, map_one]

theorem reduce_special [IsLocalRing R] (i₀ : n) (hπ : π ∈ maximalIdeal R)
    (hs : Function.Surjective q) (hker : RingHom.ker q ≤ Ideal.span {π}) :
    (principalSL (n := n) π).map (GeneralLinearGroup.map q) = principalSL (q π) := by
  apply le_antisymm
  · rintro _ ⟨A,hA,rfl⟩; exact map_principalSL hA
  intro A hA
  let f := Function.surjInv hs
  have hf := Function.rightInverse_surjInv hs
  let X := A.val.map f
  have hX : q.mapMatrix X = A.val := Matrix.ext fun i j => hf _
  have hd : X.det - 1 ∈ RingHom.ker q := by
    rw [RingHom.mem_ker, map_sub, map_one, RingHom.map_det, hX, sub_eq_zero]
    exact congrArg Units.val (show GeneralLinearGroup.det A = 1 from hA.2)
  have hQ : RingHom.ker q ≤ maximalIdeal R :=
    hker.trans ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨B,hB,he⟩ := correct_one_row i₀ hQ hd
  have hBA : q.mapMatrix B.val = A.val := by
    rw [← hX, ← sub_eq_zero, ← map_sub]
    exact Matrix.ext fun i j => RingHom.mem_ker.mp (he i j)
  refine ⟨B, ⟨mem_principal.mpr ?_, hB⟩, Units.ext hBA⟩
  intro i j
  rw [pow_one]
  have hI : Ideal.comap q (Ideal.span {q π}) = Ideal.span {π} := by
    have h := Ideal.comap_map_of_surjective' q hs (Ideal.span {π})
    rwa [Ideal.map_span, Set.image_singleton, sup_eq_left.mpr hker] at h
  rw [← hI, Ideal.mem_comap]
  change (q.mapMatrix (B.val - 1)) i j ∈ _
  rw [map_sub, hBA, map_one]
  simpa only [pow_one] using mem_principal.mp hA.1 i j

theorem marker_det (i : n) (u : Rˣ) : GeneralLinearGroup.det (marker i u) = u := by
  apply Units.ext
  change (diagonal (fun j => if j = i then u.val else 1)).det = _
  simp [det_diagonal]

theorem marker_map (i : n) (u : Rˣ) (q : R →+* T) :
    GeneralLinearGroup.map q (marker i u) = marker i (Units.map q.toMonoidHom u) := by
  apply Units.ext
  ext j k
  change q ((diagonal (fun a => if a = i then u.val else 1)) j k) =
    (diagonal (fun a => if a = i then q u.val else 1)) j k
  by_cases h : j = k
  · subst k; simp [apply_ite q]
  · simp [diagonal_apply_ne _ h]

theorem marker_compatible {A : Type*} [CommRing A] {v : Aˣ} {u : Rˣ}
    (i : n) {s : A →+* T} (h : s v.val = q u.val) :
    GeneralLinearGroup.map s (marker i v) = GeneralLinearGroup.map q (marker i u) := by
  rw [marker_map, marker_map]
  exact congrArg (marker i) (Units.ext h)

#print axioms reduce_special
end NewProof.Diagonal
