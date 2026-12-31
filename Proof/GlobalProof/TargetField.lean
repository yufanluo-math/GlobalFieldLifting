module

public import GlobalProof.Curve
public import GlobalProof.Frob
public import GlobalProof.Finiteness
public import NewProof.LocalOpenTame
public import NewProof.SelmerPrimaryTame
public import NewProof.SelmerPrimaryPrime
public import NewProof.LocalCombined
public import NewProof.TowerCommon

@[expose] public section


/-!
# A common residue extension for a finite set of primes of a function field

At every prime, the residue characteristic is different from p. Hence the
same tame construction applies at every member of the set S. The extension
also contains an eigenvalue for each residual invertible matrix, for use at
primes where a quadratic character introduces ramification.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Local Matrix
variable {K : Type} [Field K] {p : ℕ} {S : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem Frame.initial_set (M : Frame K) (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] {H : Type} [Group H]
    {ρ : Γ →* H} (ha : IsLocallyConstant ρ) :
    ∃ S : Finset (FinPrime K), S.Nonempty ∧ M.sites.Supported S ρ := by
  classical
  let h := finite_ramification_lc F (ρ := ρ) ha
  obtain ⟨v⟩ := nonempty_prime F (K:=K)
  refine ⟨insert v h.toFinset, Finset.insert_nonempty _ _, M.support_iff.mpr ?_⟩
  intro u hu
  by_contra hr
  exact hu (Finset.mem_insert_of_mem (h.mem_toFinset.mpr hr))

theorem Frame.away_tame (M : Frame K) [Fact p.Prime] (c : Cross K p) (v : FinPrime K) :
    ∃ P : Subgroup (D (base v)), P.Normal ∧ TameData P p := by
  let a := base v
  let : CompactSpace (D a) := decomposition_compact K a.w
  let P := Selmer.Primary.kernel (M.tame a) p
  let : P.Normal := Selmer.Primary.normal (M.tame a) (I_normal a) (M.wildNormal a) p
  have hq := M.coprime v c.pos c.ne
  have hP : ProPrimeTo P p := Selmer.Primary.pro_prime_to (M.tame a) (M.wildNormal a) hq
  exact ⟨P,inferInstance,(Selmer.Primary.tame (M.tame a) (M.degree a) p).tameData hq hP⟩

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
local notation "Ext" => IntermediateField k (AlgebraicClosure k)

structure SuitableField (p : ℕ) (S : Finset (FinPrime K)) (ρ : Γ →* GL ι k) (L : Ext) : Prop where
  root : ∃ z : L, z^2 + z = 1
  split : SplitMatrices ι (algebraMap k L)
  away : ∀ v : S, AwayLifts p (ρ.comp (D (base v.val)).subtype) L

/-- No ramification assumption on ρ is needed to choose the field. -/
theorem Frame.choose_suitable_field (M : Frame K) [Fact p.Prime] (c : Cross K p)
    [Nonempty ι] [Finite k] [CharP k p] {ρ : Γ →* GL ι k}
    (ha : IsLocallyConstant ρ) (S : Finset (FinPrime K)) :
    ∃ L : Ext, Finite L ∧ Fintype.card ι ^ 2 < Nat.card L ∧ SuitableField p S ρ L := by
  let H (v : S) := localGroup v.val
  let : ∀ v : S, CompactSpace (H v) := fun v => decomposition_compact K (base v.val).w
  choose P hP using fun v : S => M.away_tame c v.val
  let : ∀ v : S, (P v).Normal := fun v => (hP v).1
  obtain ⟨A,hA,hbig⟩ := NewProof.Number.large_field k (Fintype.card ι ^ 2)
  obtain ⟨E,hE,hAE,h⟩ := common_away_field H P (fun v => (hP v).2)
    (fun v => ρ.comp (D (base v.val)).subtype)
    (fun _ => ha.comp_continuous continuous_subtype_val) A
  obtain ⟨L,hL,hEL,hr,hs⟩ := choose_eigen_field ι E
  let i : A →ₐ[k] L := IntermediateField.inclusion (hAE.trans hEL)
  exact ⟨L,hL,hbig.trans_le (Nat.card_le_card_of_injective i i.injective),hr,hs,
    fun v => (h v).mono hEL⟩

#print axioms Frame.initial_set
#print axioms Frame.away_tame
#print axioms Frame.choose_suitable_field
end GlobalProof.FF
end
