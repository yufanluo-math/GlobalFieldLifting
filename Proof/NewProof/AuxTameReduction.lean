module

public import NewProof.AuxTameSplit
public import NewProof.AuxTameSaturation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Exact image in the two tame readings at unramified inertia
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix
variable {I R S : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]
    {i j : I} {D : R} {x : I → Rˣ}

theorem map_smul_matrix (f : R →+* S) (a : R) (A : Matrix I I R) :
    f.mapMatrix (a • A) = f a • f.mapMatrix A := by
  ext k l
  exact map_mul f a _

theorem map_root (f : R →+* S) (i j : I) :
    f.mapMatrix (N i j) = N i j := by
  rw [N,RingHom.mapMatrix_apply,Matrix.map_single,map_one]

theorem map_alpha (f : R →+* S) (A : Matrix I I R) :
    f (alpha i j A) = alpha i j (f.mapMatrix A) := by
  change f (if _ then A i i else A i i - A j j) =
    if _ then f (A i i) else f (A i i) - f (A j j)
  split <;> simp

theorem map_trace (f : R →+* S) (A : Matrix I I R) :
    f A.trace = (f.mapMatrix A).trace :=
  AddMonoidHom.map_trace _ _

theorem lift_horizontal (h : i ≠ j) (f : R →+* S) (hf : Function.Surjective f)
    {A : Matrix I I S} (ht : A.trace = 0) (ha : alpha i j A = 0) :
    ∃ Z : Matrix I I R, Z.trace = 0 ∧ alpha i j Z = 0 ∧ f.mapMatrix Z = A := by
  choose z hz using fun a b => hf (A a b)
  let U := Matrix.of z
  have he : f.mapMatrix U = A := Matrix.ext hz
  obtain ⟨P,Q,hp,hq,ap,aq⟩ := split_functionals (R := R) h
  obtain ⟨hu,hv⟩ := horizontal_mem hp hq ap aq U
  refine ⟨horizontal i j P Q U,hu,hv,?_⟩
  change f.mapMatrix (U - alpha i j U • P - U.trace • Q) = _
  rw [map_sub,map_sub,map_smul_matrix,map_smul_matrix,map_alpha,map_trace,he,ha,ht,
    zero_smul,zero_smul,sub_zero,sub_zero]

theorem unramified_image [IsDomain R] (gap : Gap D x) (hD : D ≠ 0) (h : i ≠ j)
    (f : R →+* S) (hf : Function.Surjective f) (A B : Matrix I I S) :
    (∃ z ∈ tangent D x h 0, f.mapMatrix (z false) = A ∧ f.mapMatrix (z true) = B) ↔
      A.trace = 0 ∧ (if Fintype.card I = 2 then A i i else A i i - A j j) = 0 ∧
      ∃ u : S, B = u • N i j := by
  change _ ↔ A.trace = 0 ∧ alpha i j A = 0 ∧ _
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    obtain ⟨ht,ha,b,hb⟩ := (unramified gap hD z h).mp hz
    exact ⟨by rw [← map_trace,ht,map_zero],by rw [← map_alpha,ha,map_zero],
      f b,by rw [hb,map_smul_matrix,map_root]⟩
  · rintro ⟨ht,ha,b,rfl⟩
    obtain ⟨Z,ht',ha',hZ⟩ := lift_horizontal h f hf ht ha
    obtain ⟨c,rfl⟩ := hf b
    refine ⟨pair Z (c • N i j),(unramified gap hD _ h).mpr ⟨ht',ha',c,rfl⟩,hZ,?_⟩
    change f.mapMatrix (c • N i j) = _
    rw [map_smul_matrix,map_root]

#print axioms unramified_image
end NewProof.AuxTame
