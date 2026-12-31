module

public import Unconditional.EulerRestrict
public import Unconditional.EulerCosets
public import Unconditional.EulerCharacters
public import Unconditional.EulerSupport

@[expose] public section


/-!
# A uniform bound on a cyclic layer from a bounded-index splitting field
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

theorem layer_count (F₀ : Type) [Field F₀] [Finite F₀]
    (S : Finset (FinPrime K)) (T : NewProof.Selmer.Action ℤ ((Y).group S))
    (fin : Finite T.M) {j : ℕ} (kill : ∀ x : T.M, p^j • x = 0)
    {V : Type} [Group V] [Finite V] (q : (Y).group S →* V) (hq : Function.Surjective q)
    (M : IntermediateField K Ω) [FiniteDimensional K M]
    [Algebra (RatFunc F₀) M] [FunctionField F₀ M] (cross : Cross M p)
    {ζ : M} (hz : IsPrimitiveRoot ζ p)
    {k : Type} [Field k] [Finite k] [Algebra k M] [IsFunctionField k M]
    {P : Place k M} (hP : P.deg = 1) {g s c : ℕ} (hg : genusInt k M ≤ g)
    (U : Finset (Place k M)) (hs : U.card ≤ s)
    (hu : ∀ v : FinPrime M, intrinsicPrime k v ∉ U → below K v ∉ S)
    (hd : finrank K M ≤ c * Nat.card V)
    (hqM : ∀ a ∈ M.fixingSubgroup, q ((Y).proj S a) = 1)
    (htM : ∀ a ∈ M.fixingSubgroup, T.act ((Y).proj S a) = 1) :
    let R := T.restrict q.ker.subtype continuous_subtype_val
    Finite R.cycles ∧ Nat.card R.cycles ≤
      Nat.card T.M ^ c * (classBound p g s + 1) ^ Nat.card T.M := by
  intro R
  let r := (Y).proj S
  let ρ := r.comp (restriction M)
  have hm (b : Gal(AlgebraicClosure M/M)) : restriction M b ∈ M.fixingSubgroup := by
    rw [← restriction_range]
    exact ⟨b,rfl⟩
  let i : Gal(AlgebraicClosure M/M) →* q.ker :=
    ρ.codRestrict q.ker (fun b => hqM _ (hm b))
  have hi : Continuous i :=
    ((Y).quotient S).continuous.comp (restriction_continuous M) |>.subtype_mk _
  have hact (b) : R.act (i b) = 1 := htM _ (hm b)
  have hindex := relative_index M r ((Y).quotient S).surjective q hq i (fun _ => rfl) hd
  have hx (b) (h : outsideSet U b) : i b = 1 := by
    obtain ⟨a,t,ha,ht,rfl⟩ := h
    exact Subtype.ext (kill_transfer S (overEmbedding M) a (hu a.v ha) t ht)
  have hb := characters F₀ cross hz hP hg U hs kill
  exact coset_count R fin i hi hact hindex hx hb

#print axioms layer_count
end GlobalProof.FF.EulerGrowth
end
