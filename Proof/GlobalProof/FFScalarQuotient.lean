module

public import GlobalProof.FFScalarCommon
public import GlobalProof.FFScalarTranspose

@[expose] public section


/-!
# Descent to all nonempty supports

The degree-three assertion follows from vanishing, without any
restriction on the parity of p. The scalar character is the reduction
of the full cyclotomic character on the same ramification quotient.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Selmer NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Moving.Number
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {K : Type} [Field K] {p j m : ℕ} [Fact p.Prime]
  {ν : Invariant K} {M : Frame K} (T : Transitive K) (c : Cross K p)
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "X" => M.sites
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "ε₀" => NewProof.Local.cycloDigits K (AlgebraicClosure K) p j
local notation "A" => ZMod (p^j)
local notation "S[" t "]" => Inertia.places M.sites t
local notation "π[" t "]" => Places.proj (Y) (S[t])
local notation "H[" t "]" => M.byInertia T (S[t])

def quotientCyclo (S : Finset (FinPrime K)) : (Y).group S →* ℤ_[p]ˣ :=
  (Y).descend S ε (isClosed_eq (cyclotomicCharacter.continuous p K (AlgebraicClosure K))
    continuous_const) (fun v _ => cyclo_inertia c (base v))

def Coordinates (M : Frame K) {m : ℕ} [NeZero m] (ν : Invariant K)
    {u : G →* (ZMod m)ˣ} (J : ScalarInvariants M.sites u) : Prop :=
  ∀ b (a : scalarCycles (u.comp (M.sites.decomp b).subtype)),
    embed m (J b ((scalarBoundaries _).mkQ a)) =
    ν b.1 1 (fun g h => embed m (a.val g h))

private theorem change_character [NeZero m] {u v : G →* (ZMod m)ˣ}
    (e : v = u) (J : ScalarInvariants M.sites u) (co : Coordinates M ν J) :
    ∃ J' : ScalarInvariants M.sites v, Coordinates M ν J' ∧ extended J = extended J' := by
  subst v
  exact ⟨J,co,rfl⟩

include c in
theorem Common.quotient (h : Common p ν A) (J : ScalarInvariants M.sites ε₀)
    (co : Coordinates M ν J) (Sa : Finset (FinPrime K)) (hn : Sa.Nonempty) :
    QuotientLaws X Sa ε₀ (extended J) (Y).proj (M.byInertia T) where
  finite S sub D fin := (h.finite S (hn.mono sub) D j fin (killed (p^j))).1
  localization := by
    intro V _ t _ sub ω lc _
    let : TopologicalSpace (ZMod (p^j)) := ⊥
    let : DiscreteTopology (ZMod (p^j)) := ⟨rfl⟩
    have zero := h.high (S[t]) (hn.mono sub) (primal (unitRep (p^j)) lc) j
      (inferInstanceAs (Finite (ZMod (p^j)))) (killed (p^j))
      (continuousAction (unitRep (p^j)) lc)
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact scalar_high (placeMap X t (π[t])) (H[t]).place_continuous ω lc
      (fun z hz _ => zero z hz) x (fun i => congrFun hx i)
  duality := by
    intro V _ t dt sub Γ U _ _ _ _ _ _ _ σ χ ρ lc e
    let θ := quotientCyclo c (S[t])
    have dig (g : (Y).group (S[t])) :
        (χ (σ g)).val = PadicInt.toZModPow j (θ g).val := by
      obtain ⟨x,rfl⟩ := ((Y).quotient (S[t])).surjective g
      exact congrArg Units.val (DFunLike.congr_fun e x)
    have cover (v : FinPrime K) : v ∈ S[t] ↔ ∃ i, (t i).1.v = v := by
      simp only [Inertia.places,Finset.mem_image,Finset.mem_univ,true_and]
      rfl
    obtain ⟨W⟩ := h.cup (S[t]) (hn.mono sub) V (fun i => (t i).1) dt cover
      (fun _ => 1) (placeMap X t (π[t])) (H[t]).place_continuous (by
        intro i x
        rw [one_mul,inv_one,mul_one]
        rfl) θ rfl (primal ρ lc) (cartier σ ρ χ lc) j (twistedDual ρ χ lc θ dig)
        (continuousAction ρ lc)
    obtain ⟨J',co',he⟩ := change_character e J co
    rw [he]
    exact transpose_of_cup ρ χ (H[t]) lc θ dig (fun i => ν (t i).1 1) J'
      (fun i => co' (t i)) W

#print axioms Common.quotient
end GlobalProof.FF.Scalar
end
