module

public import NewProof.StateRise

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The induction in the height. The number of blocks is fixed before
the induction hypothesis is invoked, using only the target ring and
abelian coordinates and the size of the exact determinant-one kernel. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]

variable {W : Base X σ ρ ε p r h}


structure Sources (W : Base X σ ρ ε p r h) where
  chi : Γ →* (ZMod p)ˣ
  chiHigh : Γ →* (ZMod (p^r))ˣ
  inv : Invariants X p
  low : ArithmeticAt X σ chi p W.init
  high : ArithmeticAt X σ chiHigh p W.init
  duality : ∀ (M : Type) [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    (a : Γ →* (M ≃ₗ[ZMod p] M)), Nonempty (Inputs X σ a chi inv W.init)

variable (Z : Sources W)

omit [CharP k p] in
theorem Sources.at_more {S : Finset P} (inc : W.init ⊆ S)
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    (a : Γ →* (M ≃ₗ[ZMod p] M)) : Nonempty (Inputs X σ a Z.chi Z.inv S) := by
  obtain ⟨u⟩ := Z.duality M a
  exact ⟨⟨u.cheb,u.cont,fun b hb => u.frob b (fun e => hb (inc e)),u.inertia.mono inc,
    fun b hb => u.free b (fun e => hb (inc e)),fun b hb => u.local_data b (fun e => hb (inc e)),
    fun b hb => u.unram b (fun e => hb (inc e)),fun L _ t dt e =>
      u.compact L t dt (inc.trans e)⟩⟩

omit [CharP k p] in
theorem Sources.more_high {S : Finset P} (inc : W.init ⊆ S) : ArithmeticAt X σ Z.chiHigh p S :=
  ⟨fun T e => Z.high.ar T (inc.trans e),Z.high.ram.mono inc⟩

variable [Finite k] [Finite E] [Fintype Γ] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]

theorem layers (p : ℕ) (D k' ι : Type) [Field k'] [CharP k' p] [Fintype ι]
    [DecidableEq ι] (hj : 1 ≤ j) : Elementary (gamma (ι := ι) (aug D k' (j+1)) j) p := by
  let : CharP (Alg D k' (j+1)) p := char_alg (Nat.le_add_left 1 j)
  apply gamma_elementary _ _ 1 hj (aug_zero _ _ _)
  rw [CharP.cast_eq_zero]
  exact Ideal.zero_mem _

include Z in
theorem induction_step (i₀ : ι) (lb : 2 ≤ j) (le : j+1 ≤ h)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y], Reached W Y j)
    (D : Type) [Fintype D] [DecidableEq D] : Reached W D (j+1) := by
  let : Module (ZMod p) k := actZMod p k
  let : Finite (Alg D k (j+1)) := finite_alg
  have hj : 1 ≤ j := le_trans (by decide : 1 ≤ 2) lb
  have e := layers p D k ι hj
  let c := State.bound ι k D p r hj
  let n := (c+c+c+c)*(p-1)*equationCount
    (GL ι (Alg D k j) × Extras k E D (p^r)) e.Carrier p
  obtain ⟨L,inst,t,⟨F⟩⟩ := ih (D × Fin (n+1))
  let : Fintype L := inst
  have more := F.old
  have th : ArithmeticAt X σ Z.chi p (places X t) :=
    ⟨fun T v => Z.low.ar T (more.trans v),Z.low.ram.mono more⟩
  exact F.step le i₀ e.kernel (Z.at_more more _) th
    (by change n < Fintype.card (Fin (n+1)); rw [Fintype.card_fin]; exact Nat.lt_succ_self n)

include Z in
theorem from_first (i₀ : ι)
    (base : ∀ (Y : Type) [Fintype Y] [DecidableEq Y], Reached W Y 2) (lb : 2 ≤ j) (le : j ≤ h) :
    ∀ (D : Type) [Fintype D] [DecidableEq D], Reached W D j := by
  induction j,lb using Nat.le_induction with
  | base => exact base
  | succ j hj ih => exact induction_step Z i₀ hj le (ih (by omega))

#print axioms induction_step
#print axioms from_first
end NewProof.Trunc
end
