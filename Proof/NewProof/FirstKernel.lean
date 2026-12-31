module

public import NewProof.StateInduction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The first order module realized as an abelian subgroup of an
actual matrix group times the group of characters. Its defining
condition on determinants is exact and therefore incorporates the
trace relation automatically. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]

variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D]


abbrev Pair (D ι k : Type) [Field k] [Fintype ι] [DecidableEq ι] (m : ℕ) :=
  GL ι (Alg D k 2) × Vec D m

abbrev fstM (A : G →* Pair D ι k (p^r)) := (MonoidHom.fst _ _).comp A
abbrev sndM (A : G →* Pair D ι k (p^r)) := (MonoidHom.snd _ _).comp A

def coupling (D ι k : Type) [Fintype D] [Fintype ι] [DecidableEq ι] [Field k] [CharP k p]
    (cap : 2 ≤ p^r) : Subgroup (Pair D ι k (p^r)) :=
  ((principal (aug D k 2) 1).prod ⊤) ⊓ fixed ι (torus D k (by decide : 1 ≤ 2) cap)

omit [DecidableEq D] in
theorem coupled {cap : 2 ≤ p^r} (x : Pair D ι k (p^r)) :
    x ∈ coupling D ι k cap ↔ resGL (by decide : 1 ≤ 2) x.1 = 1 ∧
      GeneralLinearGroup.det x.1 = torus D k (by decide : 1 ≤ 2) cap x.2 := by
  rw [← principal_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Subgroup.mem_top _⟩,h.2⟩⟩

omit [DecidableEq D] in
theorem coupling_normal (cap : 2 ≤ p^r) : (coupling D ι k cap).Normal := by
  constructor
  intro x hx y
  obtain ⟨ha,hb⟩ := (coupled x).mp hx
  rw [coupled]
  simp only [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,map_mul,map_inv,
    ha,hb,mul_one,mul_inv_cancel]
  constructor
  · trivial
  · simp [mul_comm,mul_left_comm]

omit [DecidableEq D] in
theorem coupling_elementary (cap : 2 ≤ p^r) : Elementary (coupling D ι k cap) (p^r) := by
  have h : (aug D k 2)^(1+1) = ⊥ := aug_zero _ _ _
  constructor
  · intro x hx y hy
    exact Prod.ext (layers_commute h hx.1.1 hy.1.1) (mul_comm x.2 y.2)
  · intro x hx
    apply Prod.ext
    · refine (map_pow (MonoidHom.fst _ _) x (p^r)).trans ?_
      change x.1 ^ (p^r) = 1
      apply Units.ext
      rw [Units.val_one,← sub_eq_zero,power_identity h hx.1.1]
      let : CharP (Alg D k 2) p := char_alg (by decide)
      have en : r ≠ 0 := by
        intro he
        rw [he,pow_zero] at cap
        omega
      rw [← Nat.cast_smul_eq_nsmul (Alg D k 2),Nat.cast_pow,CharP.cast_eq_zero,zero_pow en,zero_smul]
    · exact (map_pow (MonoidHom.snd _ _) x (p^r)).trans (vector_power x.2)

def pairOf (W : Base X σ ρ ε p r h) (v : Shape D ι k h) : Pair D ι k (p^r) :=
  (redGL W.two (v.inertia W.hh),v.value (p^r))

omit [DecidableEq P] in
theorem pair_mem (W : Base X σ ρ ε p r h) (v : Shape D ι k h) :
    pairOf W v ∈ coupling D ι k (W.two.trans W.cap) := by
  rw [coupled]
  constructor
  · exact (red_res (by decide : 1 ≤ 2) W.two _).trans (v.residual W.hh)
  · exact (GeneralLinearGroup.map_det (reduce W.two) _).trans
      ((congrArg (umap (reduce W.two)) (v.determinant W.hh W.cap)).trans
       (red_torus (by decide : 1 ≤ 2) W.two W.cap _))

#print axioms coupling_elementary
#print axioms pair_mem
end NewProof.Trunc
end
