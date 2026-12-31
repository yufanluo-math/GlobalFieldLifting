module

public import Unconditional.GlobalEuler

@[expose] public section


/-!
# A one-sided Euler inequality from growth in a cyclic tower

We use the inverse Euler ratio. Its numerator counts continuous crossed
homomorphisms. For an extension of modules its value is at least the
product of the two values for the end terms. In particular no assumption
on third cohomology is needed.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer GlobalProof.FF.GlobalLong LiftingAudit.FiniteSelmerExactCount
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Small (T : Action R G) : Prop where
  fin : Finite T.M
  finZ : Finite T.cycles
  fin2 : Finite T.H2

def ratio (T : Action R G) : ℚ :=
  (Nat.card T.cycles : ℚ) / ((Nat.card T.H2 : ℚ) * Nat.card T.M)

variable {A B C : Action R G}

theorem from_cohomology (h : Finite A.M) (h1 : Finite A.H1) (h2 : Finite A.H2) :
    Small A := by
  have hl : 0 < Nat.card A.H1 * Nat.card A.M := Nat.mul_pos Nat.card_pos Nat.card_pos
  rw [A.card_H1] at hl
  exact ⟨h,Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_right hl).ne',h2⟩

theorem Small.fin1 (h : Small A) : Finite A.H1 := by
  haveI := h.finZ
  exact Finite.of_surjective A.cl A.d.range.mkQ_surjective

theorem Small.ratio_pos (h : Small A) : 0 < ratio A := by
  haveI := h.fin
  haveI := h.finZ
  haveI := h.fin2
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos)
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))

theorem Small.ratio_eq (h : Small A) : ratio A =
    (Nat.card A.H1 : ℚ) / ((Nat.card A.H2 : ℚ) * Nat.card A.H0) := by
  haveI := h.fin
  haveI := h.fin2
  have h2 : (0 : ℚ) < Nat.card A.H2 := Nat.cast_pos.mpr Nat.card_pos
  have hm : (0 : ℚ) < Nat.card A.M := Nat.cast_pos.mpr Nat.card_pos
  have h0 : (0 : ℚ) < Nat.card A.H0 := Nat.cast_pos.mpr Nat.card_pos
  rw [ratio,div_eq_div_iff (mul_pos h2 hm).ne' (mul_pos h2 h0).ne']
  have he : (Nat.card A.H1 : ℚ) * Nat.card A.M =
      (Nat.card A.cycles : ℚ) * Nat.card A.H0 := by exact_mod_cast A.card_H1
  rw [← mul_assoc,mul_right_comm,← he]
  ring

theorem Small.euler (h : Small A) (hr : ratio A = 1) : Euler A := by
  haveI := h.fin
  haveI := h.fin2
  have h2 : (0 : ℚ) < Nat.card A.H2 := Nat.cast_pos.mpr Nat.card_pos
  have h0 : (0 : ℚ) < Nat.card A.H0 := Nat.cast_pos.mpr Nat.card_pos
  rw [h.ratio_eq,div_eq_iff (mul_pos h2 h0).ne',one_mul] at hr
  exact ⟨h.fin,h.fin1,by exact_mod_cast hr⟩

variable {i : A.Hom B} {r : B.Hom C} (ex : Action.Exact i r)
include ex in
theorem small_extension (ha : Small A) (hc : Small C) : Small B := by
  haveI := ha.fin
  haveI := hc.fin
  haveI := ha.finZ
  haveI := hc.finZ
  haveI := ha.fin2
  haveI := hc.fin2
  have fm : Nat.card B.M = Nat.card A.M * Nat.card C.M :=
    card_exact i.map.toAddMonoidHom r.map.toAddMonoidHom ex.inj ex.onto ex.exact
  have fz : Nat.card B.cycles =
      Nat.card A.cycles * Nat.card r.z.toAddMonoidHom.range := by
    rw [card_map r.z.toAddMonoidHom,ker_range (a:=i.z.toAddMonoidHom) (b:=r.z.toAddMonoidHom) ex.exact_z,
      ← card_inj i.z.toAddMonoidHom (i.z_injective ex.inj)]
  haveI : Finite B.cycles := Nat.finite_of_card_ne_zero
    (by rw [fz]; exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne')
  have he := card_H2_range ex
  have hpos := Nat.mul_pos (show 0 < Nat.card B.cycles * Nat.card A.H2 from
    Nat.mul_pos Nat.card_pos Nat.card_pos) (show 0 < Nat.card (h2 r).toAddMonoidHom.range from
      Nat.card_pos)
  rw [← he] at hpos
  exact ⟨Nat.finite_of_card_ne_zero (by rw [fm]; exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'),
    inferInstance, Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_left hpos).ne'⟩

include ex in
theorem ratio_mul_le (ha : Small A) (hc : Small C) : ratio A * ratio C ≤ ratio B := by
  have hb := small_extension ex ha hc
  haveI := ha.fin
  haveI := hc.fin
  haveI := hb.fin
  haveI := ha.fin2
  haveI := hc.fin2
  haveI := hb.fin2
  have hm := card_exact i.map.toAddMonoidHom r.map.toAddMonoidHom ex.inj ex.onto ex.exact
  have he := card_H2_range ex
  have hle := Nat.card_le_card_of_injective (fun x : (h2 r).toAddMonoidHom.range => x.val)
    Subtype.val_injective
  have hp {T : Action R G} (h : Small T) :
      0 < (Nat.card T.H2 : ℚ) * (Nat.card T.M : ℚ) := by
    haveI := h.fin
    haveI := h.fin2
    exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  rw [ratio,ratio,ratio,div_mul_div_comm,div_le_div_iff₀ (mul_pos (hp ha) (hp hc)) (hp hb)]
  norm_cast
  change Nat.card B.M = _ at hm
  rw [← mul_assoc,he,hm]
  calc
    _ ≤ Nat.card B.cycles * Nat.card A.H2 * Nat.card C.H2 *
        (Nat.card A.M * Nat.card C.M) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
    _ = _ := by ring

#print axioms ratio_mul_le
end GlobalProof.FF.EulerGrowth
end
