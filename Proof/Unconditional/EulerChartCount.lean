module

public import Unconditional.EulerRigidity

@[expose] public section


/-!
# Counting reduced divisor representatives

The estimates here depend only on p and four dimensions of spaces of
sections. In particular, they do not involve the size of the constant
field.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
attribute [local instance 2500] Submodule.module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

def sectionBound (p r : ℕ) : ℕ :=
  ((r + r*r) * (r + p*r) + 1) ^ (r + r*r)

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {X T Z H : Submodule k K} {p r : ℕ}

theorem dimension_bound [FiniteDimensional k X] [FiniteDimensional k T]
    [FiniteDimensional k Z] [FiniteDimensional k H] (φ : X →ₗ[k] k)
    (hX : finrank k X ≤ r) (hT : finrank k T ≤ r)
    (hZ : finrank k Z ≤ r) (hH : finrank k H ≤ r) {n : ℕ} (hn : n ≤ r) :
    finrank k (Features Z H (Fin n) p) ^ finrank k (Delta φ T (Fin n)) ≤ sectionBound p r := by
  have he : finrank k (Features Z H (Fin n) p) ≤ (r + r*r) * (r + p*r) + 1 := by
    simp only [Features,Tests,finrank_pi_fintype,finrank_prod,Finset.sum_const,
      Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
    apply Nat.le_succ_of_le
    exact Nat.mul_le_mul (Nat.add_le_add hn (Nat.mul_le_mul hn hn))
      (Nat.add_le_add hZ (Nat.mul_le_mul_left _ hH))
  letI : Module.Free k φ.ker := Module.Free.of_basis (Basis.ofVectorSpace k φ.ker)
  have hd : finrank k (Delta φ T (Fin n)) ≤ r + r*r := by
    change finrank k (φ.ker × (Fin n → T)) ≤ _
    rw [finrank_prod,finrank_pi_fintype]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.add_le_add ((Submodule.finrank_le φ.ker).trans hX) (Nat.mul_le_mul hn hT)
  exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

variable [IsFunctionField k K] {A B C : Divisor k K}

theorem normalized_section (ha : 0 ≤ A) {x : K} (hx : x ≠ 0)
    (hd : divisor x = p • (A-C)) :
    let X := L (p • C)
    ∃ (i : Fin (finrank k X)) (u : X), u.val ≠ 0 ∧ divisor u.val = p • (A-C) ∧
      (finBasis k X).coord i u = 1 := by
  intro X
  let z : X := ⟨x,x_section hx hd ha⟩
  let b := finBasis k X
  obtain ⟨i,hi⟩ : ∃ i, b.coord i z ≠ 0 := by
    by_contra! h
    have he : b.repr z = 0 := DFunLike.ext _ _ (fun i => h i)
    have hz : z = 0 := b.repr.map_eq_zero_iff.mp he
    exact hx (congrArg Subtype.val hz)
  let c := (b.coord i z)⁻¹
  have hc : algebraMap k K c ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr
    (inv_ne_zero hi)
  refine ⟨i,c • z,?_,?_,?_⟩
  · rw [Submodule.coe_smul,Algebra.smul_def]; exact mul_ne_zero hc hx
  · rw [Submodule.coe_smul,Algebra.smul_def,divisor_mul hc (show z.val ≠ 0 from hx),
      divisor_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _) hc,zero_add]
    exact hd
  · change b.coord i (c • z) = 1
    rw [map_smul,smul_eq_mul]; exact inv_mul_cancel₀ hi

theorem chart_count {J : Type} [Finite J] (hp : 0 < p) (hp' : (p : K) ≠ 0)
    (hB : 0 ≤ B)
    (hX : finrank k (L (p • C)) ≤ r) (hY : finrank k (L B) ≤ r)
    (hZ : finrank k (L (p • (B-C))) ≤ r) (hH : finrank k (L (p • B)) ≤ r)
    (a : J → Divisor k K) (hinj : Function.Injective a)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, finrank k (L (a i)) = 1)
    (hg : ∀ i v, a i v ≠ 0 → L (B-a i) ≠ L (B-a i-pointDivisor v))
    (x : J → L (p • C)) (hx : ∀ i, (x i).val ≠ 0)
    (hd : ∀ i, divisor (x i).val = p • (a i-C))
    (φ : L (p • C) →ₗ[k] k) (hs : ∀ i, φ (x i) = 1) :
    Nat.card J ≤ 2^r * sectionBound p r := by
  classical
  let Y := L B
  let n := finrank k Y
  let b := ambient Y
  have hv (i : J) : L (B-a i) ≤ Submodule.span k (Set.range b) := by
    rw [ambient_span]
    exact L_mono (sub_le_self _ (ha i))
  choose t y ht hy hspan using fun i => projected_family _ b (hv i)
  have hxi : Function.Injective x := by
    intro i j e
    apply hinj
    have he := hd i
    rw [e,hd] at he
    exact (sub_left_inj.mp ((nsmul_right_injective hp.ne') he)).symm
  have hc : Nat.card (Finset (Fin n)) ≤ 2^r := by
    rw [Nat.card_eq_fintype_card,Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hY
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  apply fibre_count t
  intro s
  let R := {i : J // t i = s}
  let T := chart Y s
  have hle : T ≤ Y := chart_le s
  have htd (i : R) : Disjoint (L (B-a i.val)) T := by
    have hh := ht i.val
    rw [i.property] at hh
    exact hh
  have hm (i : R) (l : Fin n) : b l - y i.val l ∈ T := by
    have hh := hy i.val l
    rw [i.property] at hh
    exact hh
  have hdif (i j : R) (l : Fin n) : y j.val l - y i.val l ∈ T := by
    simpa using T.sub_mem (hm i l) (hm j l)
  have ht' (i : R) := rigid hp hp' (ha i.val) (hr i.val) (hx i.val) (hd i.val) φ
    (hs i.val) hle (htd i) (hspan i.val) (hg i.val)
  have hb := equations_count (φ:=φ) (T:=T) (Z:=L (p • (B-C))) (H:=L (p • B))
    (p:=p) (I:=Fin n) (J:=R) (fun i => x i.val) (fun i => y i.val)
    (fun _ _ h => Subtype.ext (hxi h)) (fun i => hs i.val) hdif
    (fun i l => z_section (hx i.val) (hd i.val) (test_in_space (hspan i.val) l))
    (fun i l => powers_section (ha i.val) hB (test_in_space (hspan i.val) l)) ht'
  exact hb.trans (dimension_bound φ hX ((chart_rank s).trans hY) hZ hH hY)

#print axioms chart_count
end GlobalProof.FF.EulerGrowth
end
