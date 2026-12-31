module

public import Unconditional.ExtensionKernelMap
public import Unconditional.ExtensionLocalCard
public import Unconditional.BrauerScalarBound
public import Unconditional.Reduction

@[expose] public section


/-!
# The cokernel of localization for a permutation module

Shapiro's map in degree two sends the kernel of localization into
the scalar kernel over the extension. Local duality and the orbit
labels bound the order of the product of local groups. The Euler
identity on the base and Shapiro's isomorphisms in degrees zero and
one then leave a factor of at most p in the cokernel.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Shapiro
open LiftingAudit.FiniteSelmerExactCount
set_option maxHeartbeats 2100000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 195000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2500] Submodule.module

abbrev range_card {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) : ℕ :=
  Nat.card f.range

theorem order_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Finite X] (f : X →+ Y) (p : ℕ)
    (h : Nat.card f.ker * Nat.card Y ≤ Nat.card X * p) : Nat.card Y ≤ range_card f * p := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := f.ker))
  rwa [range_card,← mul_assoc,← card_map]

theorem scalar_h0 (H : Type) [Group H] [TopologicalSpace H] (p : ℕ) [NeZero p] :
    Nat.card (Shapiro.trivial H p).H0 = p := by
  let A := Shapiro.trivial H p
  have h : Function.Bijective (Subtype.val : A.H0 → A.M) :=
    ⟨Subtype.val_injective,fun x => ⟨⟨x,(A.invariant_iff _).mpr (fun _ => rfl)⟩,rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective _ h)).trans (trivial_card H p)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) {S : Finset (FinPrime K)} (ns : S.Nonempty)
    {J : Subgroup ((places K).group S)}
    (M : Model F K p J) (cmp : Compatible M)
    (W : Cosets ((places K).group S) ((places M.E).group M.T))
    (hi : ∀ h, W.i h = (M.e h).val) (ec : EulerIdentity K p)
    {V : Type} [Fintype V]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "P" => Shapiro.Cosets.ind W (Shapiro.trivial _ p)

include c ns cmp hi ec in
theorem permutation_bound (a : V → Point K) (inj : Function.Injective (fun i => (a i).v))
    (cover : ∀ v, v ∈ S ↔ ∃ i, (a i).v = v)
    (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i))
    (eq : ∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) :
    Nat.card (Tuple₂ l hl (P)) ≤ range_card (X := (P).H2) («Y» := Tuple₂ l hl (P)) (loc₂ l hl (P)) * p := by
  let A := Shapiro.trivial ((places M.E).group M.T) p
  obtain ⟨b⟩ := align a inj cover f l eq
  obtain ⟨r⟩ := Normalize.rootSequence c
  have local_le := Extension.tuple_bound (actualModel (K:=K) F) r c M cmp W hi hl b
  obtain ⟨f₁,bal⟩ := ec S ns (P) 1 (finite_perm W p) (kill_perm W p)
  haveI : Finite A.H1 := Finite.of_surjective _ (W.iso1 A).2
  have balance : Nat.card A.H1 = Nat.card (P).H2 * p := by
    rw [← Nat.card_congr (Equiv.ofBijective _ (W.iso1 A)),bal,
      Nat.card_congr (Equiv.ofBijective _ (W.iso0 A))]
    exact congrArg (Nat.card (P).H2 * ·) (scalar_h0 _ p)
  haveI : Finite (P).H2 := Nat.finite_of_card_ne_zero (by
    intro h
    rw [h,zero_mul] at balance
    exact Nat.card_pos.ne' balance)
  obtain ⟨z,hz⟩ := M.root
  obtain ⟨fk,scalar⟩ := Brauer.scalar_bound M.cross hz F (fun _ => 1)
    A (fun _ _ => rfl) (AddEquiv.refl (ZMod p)) M.ne
  have ker_le := kernel_card M cmp W hi A hl b
  apply order_bound (X := (P).H2) («Y» := Tuple₂ l hl (P)) (loc₂ l hl (P)) p
  exact (Nat.mul_le_mul ker_le local_le).trans (scalar.trans_eq balance)

#print axioms permutation_bound
#check permutation_bound
end GlobalProof.FF.Extension
end
