module

public import Unconditional.EulerChartCount

@[expose] public section


/-!
# Uniform bound for prime-to-characteristic torsion in the divisor class group

The estimate is intentionally coarse. For a fixed prime p it depends
on an upper bound for the genus, and not on the constant field. We
work with a rational prime of the curve. This is harmless for the
application, which permits a fixed finite extension before restriction.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

def rankBound (p g : ℕ) : ℕ := p * (4*g + 1) + 1

def picBound (p g : ℕ) : ℕ :=
  (g+1) * (rankBound p g * (2 ^ rankBound p g * sectionBound p (rankBound p g)))

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {P : Place k K} {p g m : ℕ}

theorem rank_at_point (hp : P.deg = 1) (D : Divisor k K) (hd : 0 ≤ D) :
    (finrank k (L D) : ℤ) ≤ deg D + 1 := by
  have hn : deg ((0 : Divisor k K) - pointDivisor P) < 0 := by
    rw [map_sub,map_zero,deg_pointDivisor,hp]; decide
  have hb := increment_le_one hp (0 : Divisor k K)
  rw [zero_of_neg_deg hn] at hb
  have hh := finrank_L_le_of_le hd
  rw [map_zero] at hh
  omega

theorem representative_count {J : Type} [Finite J] (hp : 0 < p) (hp' : (p : K) ≠ 0)
    (hP : P.deg = 1) (hg : genusInt k K ≤ g) (hm : m ≤ g)
    (a : J → Divisor k K) (hinj : Function.Injective a)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, deg (a i) = m) (hr : ∀ i, finrank k (L (a i)) = 1)
    (ht : ∀ i, ∃ x : K, x ≠ 0 ∧ divisor x = p • (a i - m • pointDivisor P)) :
    Nat.card J ≤ rankBound p g * (2 ^ rankBound p g * sectionBound p (rankBound p g)) := by
  classical
  let B := (4*g+1) • pointDivisor P
  let C := m • pointDivisor P
  let X := L (p • C)
  have hb : 0 ≤ B := nsmul_nonneg (point_pos _) _
  have hc : 0 ≤ C := nsmul_nonneg (point_pos _) _
  have hB : deg B = (4*g+1 : ℕ) := by
    unfold B
    rw [map_nsmul,deg_pointDivisor,hP,nsmul_eq_mul]; simp
  have hH : finrank k (L (p • B)) ≤ rankBound p g := by
    have hh := rank_at_point hP _ (nsmul_nonneg hb p)
    rw [map_nsmul,hB,nsmul_eq_mul] at hh
    unfold rankBound
    exact_mod_cast hh
  have hY : finrank k (L B) ≤ rankBound p g := by
    have hh := rank_at_point hP B hb
    rw [hB] at hh
    have h₁ : finrank k (L B) ≤ 4*g+1+1 := by exact_mod_cast hh
    exact h₁.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hp) _)
  have hcb : C ≤ B := nsmul_le_nsmul_left (point_pos P) (by omega)
  have hX : finrank k X ≤ rankBound p g :=
    (Submodule.finrank_mono (L_mono (nsmul_le_nsmul_right hcb p))).trans hH
  have hZ : finrank k (L (p • (B-C))) ≤ rankBound p g :=
    (Submodule.finrank_mono (L_mono (nsmul_le_nsmul_right (sub_le_self B hc) p))).trans hH
  have hu (i : J) :
      ∃ (j : Fin (finrank k X)) (u : X), u.val ≠ 0 ∧ divisor u.val = p • (a i-C) ∧
        (finBasis k X).coord j u = 1 := by
    obtain ⟨x,hx,he⟩ := ht i
    exact normalized_section (ha i) hx he
  choose s x hx he hs using hu
  have hsize : Nat.card (Fin (finrank k X)) ≤ rankBound p g := by
    simpa using hX
  apply le_trans _ (Nat.mul_le_mul_right _ hsize)
  apply fibre_count s
  intro j
  let R := {i : J // s i = j}
  have hnorm (i : R) : (finBasis k X).coord j (x i.val) = 1 := by
    have h := hs i.val
    rw [i.property] at h
    exact h
  exact chart_count (J:=R) hp hp' hb hX hY hZ hH (fun i => a i.val)
    (fun _ _ e => Subtype.ext (hinj e)) (fun i => ha i.val) (fun i => hr i.val)
    (fun i _ h => generating_rank hP hg (ha i.val) ((hd i.val).le.trans (by exact_mod_cast hm)) h)
    (fun i => x i.val) (fun i => hx i.val) (fun i => he i.val) _ hnorm

theorem pic_torsion_bound [Finite k] (hp : 0 < p) (hp' : (p : K) ≠ 0)
    (hP : P.deg = 1) (hg : genusInt k K ≤ g) :
    Nat.card {c : Pic0 k K // p • c = 0} ≤ picBound p g := by
  classical
  haveI := pic_finite k K
  let J := {c : Pic0 k K // p • c = 0}
  choose m a hm ha hd hr hq using fun c : J => reduced_rep hP hg c.val
  let f (i : J) : Fin (g+1) := ⟨m i,Nat.lt_succ_of_le (hm i)⟩
  have hs : Nat.card (Fin (g+1)) = g+1 := by simp
  unfold picBound
  nth_rw 1 [← hs]
  apply fibre_count f
  intro s
  let R := {i : J // f i = s}
  have hms (i : R) : m i.val = s.val := congrArg Fin.val i.property
  have hq' (i : R) : QuotientAddGroup.mk' (principalDivisors k K)
      (a i.val - s.val • pointDivisor P) = i.val.val.val := by
    have h := hq i.val
    rw [hms i] at h
    exact h
  have hi : Function.Injective (fun i : R => a i.val) := by
    intro i j e
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change a i.val = a j.val at e
    rw [← hq' i,← hq' j,e]
  exact representative_count (J:=R) hp hp' hP hg (Nat.le_of_lt_succ s.isLt)
    (fun i => a i.val) hi (fun i => ha i.val)
    (fun i => (hd i.val).trans (congrArg Nat.cast (hms i))) (fun i => hr i.val)
    (fun i => principal_torsion i.val.property (hq' i))

#print axioms pic_torsion_bound
end GlobalProof.FF.EulerGrowth
end
