module

public import Unconditional.BrauerCupLift
public import Unconditional.BrauerTraceDescent
public import Unconditional.BrauerLocalCharacter
public import Unconditional.Reciprocity

@[expose] public section


/-! Assembly of the compact trace and cup for the given conjugated
decomposition maps. No global duality hypothesis is used. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.Lim GlobalProof.FF.Normalize
set_option Elab.async false
set_option maxRecDepth 10100
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 125000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {S : Finset (FinPrime K)} {V : Type} [Fintype V]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "Y" => GlobalProof.FF.places K
local notation "M" => actualModel (K:=K) F
include c

theorem cup_data (ns : S.Nonempty) (a : V → Point K)
    (inj : Function.Injective (fun i => (a i).v))
    (cover : ∀ v, v ∈ S ↔ ∃ i, (a i).v = v)
    (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i))
    (eq : ∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹))
    (χ : (Y).group S →* ℤ_[p]ˣ) (cχ : Continuous χ) (hχ : χ.comp ((Y).proj S) = ε)
    (T B : Selmer.Action ℤ ((Y).group S)) (j : ℕ) (e : FiniteDual T B χ j)
    [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)) :
    Nonempty (CupData l hl (fun i => Normalize.trace M r (invariants M) (a i) (f i))
      T B ht cχ e) := by
  have local_eq (i : V) : χ.comp (l i) = (ε).comp (D (a i)).subtype := by
    apply MonoidHom.ext
    intro x
    change χ (l i x) = ε x.val
    rw [eq,← MonoidHom.comp_apply,hχ,map_mul,map_mul,map_inv,
      mul_comm ((ε) (f i)),mul_inv_cancel_right]
  have digits_eq (i : V) :
      (digits j χ).comp (l i) = (digits j ε).comp (D (a i)).subtype := by
    ext x
    exact congrArg (fun u : ℤ_[p]ˣ => PadicInt.toZModPow j u.val)
      (DFunLike.congr_fun (local_eq i) x)
  choose t hval hz using fun i => local_character M r c (a i) (f i) j
  let inv := fun i => Normalize.trace M r (invariants M) (a i) (f i)
  have hr := global_reciprocity F c.ne r S ns V a inj cover f l hl eq χ cχ hχ j
  obtain ⟨tr,hs⟩ := trace_descent l hl inv cχ j t
    (fun i => by rw [digits_eq]; exact hval i)
    (fun i => by rw [digits_eq]; exact hz i) hr
  exact Cup.data_of_trace cχ e inv tr hs

#print axioms cup_data
end GlobalProof.FF.Brauer
end
