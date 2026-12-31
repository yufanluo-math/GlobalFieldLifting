module

public import NewProof.GradedRoots
public import NewProof.ElementaryLayer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Generation of the top determinant-one layer. A coefficient in the
ring can be replaced by its residue here. The arguments also apply
when p divides the size of the matrix. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded NewProof.Moving
variable {R k ι : Type} [CommRing R] [Field k] [Fintype ι] [DecidableEq ι]
  {I : Ideal R} {H : Subgroup (GL ι R)} {q : R →+* k} {t : k →+* R}
  {S : Set R} {x : R} {p j : ℕ} [NeZero p] [Module (ZMod p) k]


omit [NeZero p] [Module (ZMod p) k] in
def directions (I : Ideal R) (hj : 1 ≤ j) (H : Subgroup (GL ι R)) (x : R) (t : k →+* R) :
    AddSubgroup (Matrix ι ι k) where
  carrier := {Z | Term I j H (x • t.mapMatrix Z)}
  zero_mem' := by rw [Set.mem_ofPred_eq,map_zero,smul_zero]; exact Term.zero
  add_mem' := by
    intro u v hu hv
    rw [Set.mem_ofPred_eq,map_add,smul_add]
    exact Term.add hj hu hv
  neg_mem' := by
    intro u hu
    rw [Set.mem_ofPred_eq,map_neg,smul_neg]
    exact Term.neg hj hu

include p in
theorem roots_direction (i₀ : ι) (hj : 1 ≤ j)
    (hq : RingHom.ker q ≤ I) (ht : ∀ a, q (t a) = a)
    (hgen : I^j = Ideal.span S)
    (hN : ∀ y ∈ S, roots ι k ⊆ directions I hj H y t)
    (hx : x ∈ I^j) : ∀ Y : Matrix ι ι R, Y.trace = 0 → Term I j H (x • Y) := by
  rw [hgen] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    intro Y hy
    have hh : (q.mapMatrix Y).trace = 0 := by
      rw [RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,hy,map_zero]
    have h : Term I j H (z • t.mapMatrix (q.mapMatrix Y)) :=
      span_mem _ (hN z hz) (roots_span p i₀ _ hh)
    apply h.congr
    rw [← smul_sub]
    intro i l
    have hy' : (Y - t.mapMatrix (q.mapMatrix Y)) i l ∈ I := by
      apply hq
      change q (Y i l - t (q (Y i l))) = 0
      rw [map_sub,ht,sub_self]
    have hz' : z ∈ I^j := hgen.symm ▸ (Ideal.subset_span hz)
    rw [pow_succ]
    exact Ideal.mul_mem_mul hz' hy'
  | zero =>
    intro Y _
    rw [zero_smul]
    exact Term.zero
  | add _ _ _ _ ha hb =>
    intro Y ht'
    rw [add_smul]
    exact (ha Y ht').add hj (hb Y ht')
  | smul a z _ hz =>
    intro Y hy
    rw [smul_eq_mul,mul_comm a z,← smul_smul]
    apply hz
    rw [trace_smul,hy,smul_zero]

include p in
theorem roots_generate (i₀ : ι) (hj : 1 ≤ j)
    (hq : RingHom.ker q ≤ I) (ht : ∀ a, q (t a) = a)
    (hgen : I^j = Ideal.span S) (nil : I^(j+1) = ⊥)
    (hle : H ≤ gamma I j)
    (hN : ∀ y ∈ S, roots ι k ⊆ directions I hj H y t) : H = gamma I j := by
  have all := fun {x} (hx : x ∈ I^j) => roots_direction (p := p) i₀ hj hq ht hgen hN hx
  have cover : Covers I j H := by
    apply covers_of_elements i₀ hj
    · intro i l hil y hy
      have h := all hy _ (trace_single_eq_of_ne i l (1:R) hil)
      simpa only [smul_single,smul_eq_mul,mul_one] using h
    · intro i l _ y hy
      have tr : (diff i l (1:R)).trace = 0 := by
        rw [diff,trace_sub,trace_single_eq_same,trace_single_eq_same,sub_self]
      have h := all hy _ tr
      simpa only [diff,smul_sub,smul_single,smul_eq_mul,mul_one] using h
  apply le_antisymm hle
  intro A hA
  obtain ⟨B,hb,he⟩ := cancel_one hj (hle.trans inf_le_right) cover hA
  have e : B⁻¹ * A = 1 := Units.ext (sub_eq_zero.mp
    (deep_zero nil (mem_gamma.mp he).1))
  rwa [← inv_mul_eq_one.mp e]

#print axioms roots_generate
end NewProof.Trunc
end
