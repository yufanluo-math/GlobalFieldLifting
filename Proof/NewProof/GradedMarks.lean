module

public import NewProof.GradedApprox
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The independent-variable and one-variable versions of the marked first
layer argument. A residue matrix is realized using any lift, and the span
required of the prescribed nilpotents is over the prime field only. -/

noncomputable section
namespace NewProof.Graded
open Matrix
open scoped commutatorElement
variable {R k ι : Type*} [CommRing R] [CommRing k] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {H D : Subgroup (GL ι R)} {q : R →+* k}
variable {S : Set R} {x : R} {N : Set (Matrix ι ι k)}

/-- Residue matrices realized in the direction x by actual elements of H. -/
def marked (I : Ideal R) (H : Subgroup (GL ι R)) (q : R →+* k) (x : R) :
    AddSubgroup (Matrix ι ι k) where
  carrier := {Z | ∃ X, q.mapMatrix X = Z ∧ Term I 1 H (x • X)}
  zero_mem' := ⟨0,map_zero _,by rw [smul_zero]; exact Term.zero⟩
  add_mem' := by
    rintro _ _ ⟨X,rfl,hX⟩ ⟨Y,rfl,hY⟩
    exact ⟨X+Y,map_add _ _ _,by rw [smul_add]; exact hX.add le_rfl hY⟩
  neg_mem' := by
    rintro _ ⟨X,rfl,hX⟩
    exact ⟨-X,map_neg _ _,by rw [smul_neg]; exact hX.neg le_rfl⟩

theorem marked_lift (hq : RingHom.ker q ≤ I) (hx : x ∈ I)
    {X : Matrix ι ι R} (h : q.mapMatrix X ∈ marked I H q x) : Term I 1 H (x • X) := by
  obtain ⟨Y,he,hy⟩ := h
  apply hy.congr
  rw [← smul_sub]
  intro i j
  have hm : X i j - Y i j ∈ I := by
    apply hq
    change q (X i j - Y i j) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun Z : Matrix ι ι k => Z i j) he.symm
  rw [Matrix.smul_apply,smul_eq_mul,pow_two]
  exact Ideal.mul_mem_mul hx hm

variable {p : ℕ} [NeZero p] [Module (ZMod p) k]

omit [Fintype ι] [DecidableEq ι] in
theorem span_mem (A : AddSubgroup (Matrix ι ι k)) (h : N ⊆ A)
    {Z : Matrix ι ι k} (hz : Z ∈ Submodule.span (ZMod p) N) : Z ∈ A := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact h hz
  | zero => exact A.zero_mem
  | add _ _ _ _ hx hy => exact A.add_mem hx hy
  | smul a z _ hz =>
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
    exact A.nsmul_mem hz _

theorem marked_traceless (hq : RingHom.ker q ≤ I) (hx : x ∈ I)
    (hspan : ∀ Z : Matrix ι ι k, Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : N ⊆ marked I H q x) {X : Matrix ι ι R} (htr : X.trace = 0) :
    Term I 1 H (x • X) := by
  apply marked_lift hq hx
  apply span_mem (p:=p) _ hN
  apply hspan
  rw [RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,htr,map_zero]

theorem marked_span_direction (hq : RingHom.ker q ≤ I) (hS : S ⊆ I)
    (hgen : I ≤ Ideal.span S ⊔ I^2)
    (hspan : ∀ Z : Matrix ι ι k, Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ y ∈ S, N ⊆ marked I H q y)
    {X : Matrix ι ι R} (htr : X.trace = 0) (hx : x ∈ I) :
    Term I 1 H (x • X) := by
  have hs : ∀ y ∈ Ideal.span S, ∀ Y : Matrix ι ι R, Y.trace = 0 → Term I 1 H (y • Y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact fun _ ht => marked_traceless hq (hS hz) hspan (hN _ hz) ht
    | zero =>
      intro Y _
      rw [zero_smul]
      exact Term.zero
    | add _ _ _ _ ha hb =>
      intro Y ht
      rw [add_smul]
      exact (ha Y ht).add le_rfl (hb Y ht)
    | smul a z _ hz =>
      intro Y ht
      rw [smul_eq_mul, mul_comm a z, ← smul_smul]
      apply hz
      rw [trace_smul,ht,smul_zero]
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hgen hx)
  rw [add_smul]
  apply (hs a ha X htr).add le_rfl
  apply Term.deep
  intro i j
  exact (I^2).mul_mem_right (X i j) hb

theorem marked_covers (i₀ : ι) (hq : RingHom.ker q ≤ I) (hS : S ⊆ I)
    (hgen : I ≤ Ideal.span S ⊔ I^2)
    (hspan : ∀ Z : Matrix ι ι k, Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ y ∈ S, N ⊆ marked I H q y) :
    Covers I 1 H := by
  apply covers_of_elements i₀ le_rfl
  · intro i j hij y hy
    rw [pow_one] at hy
    have h := marked_span_direction hq hS hgen hspan hN
      (trace_single_eq_of_ne i j (1 : R) hij) hy
    simpa only [smul_single,smul_eq_mul,mul_one] using h
  · intro i j _ y hy
    rw [pow_one] at hy
    have ht : (diff i j (1:R)).trace = 0 := by
      rw [diff,trace_sub,trace_single_eq_same,trace_single_eq_same,sub_self]
    have h := marked_span_direction hq hS hgen hspan hN ht hy
    simpa only [diff,smul_sub,smul_single,smul_eq_mul,mul_one] using h

theorem marked_diagonals (hgen : I ≤ Ideal.span S ⊔ I^2)
    (hdiag : ∀ x ∈ S, ∀ i : ι, Term I 1 H (single i i x)) : Diagonals I 1 H := by
  refine ⟨S, ?_,fun i x hx => hdiag x hx i⟩
  rw [pow_one]
  exact hgen

/-- The commutators of the marked image contain every error from level two on. -/
theorem marked_commutator (i₀ : ι) (hq : RingHom.ker q ≤ I) (hS : S ⊆ I)
    (hgen : I ≤ Ideal.span S ⊔ I^2) (hnil : IsNilpotent I) (hle : H ≤ principal I 1)
    (hspan : ∀ Z : Matrix ι ι k, Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ y ∈ S, N ⊆ marked I H q y)
    (hdiag : ∀ x ∈ S, ∀ i : ι, Term I 1 H (single i i x)) :
    ⁅H,H⁆ = gamma I 2 :=
  self_comm_nilpotent i₀ hnil hle (marked_covers i₀ hq hS hgen hspan hN)
    (marked_diagonals hgen hdiag)

end NewProof.Graded
