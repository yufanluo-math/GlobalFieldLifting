module

public import NewProof.SelmerUnifiedPlaces
public import NewProof.LocalCyclotomic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The full cyclotomic character on the fixed-support quotient

Reduction of this character agrees with every prescribed finite
cyclotomic pullback. Its descent only requires the actual inertia
vanishing outside the specified support.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  {I : Type} {L : I → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
local notation "Y" => places u l


def quotientCyclo (req : ContainsRequired p S) : (Y).group S →* ℤ_[p]ˣ :=
  (Y).descend S (cyclotomic K Ω p)
    (isClosed_eq (cyclotomicCharacter.continuous p K Ω) continuous_const) (by
      rintro (v|w) hv g hg
      · exact cyclotomic_inertia v (fun h => hv (req.1 v h)) (u v) g hg
      · exact (hv (req.2 w)).elim)

theorem quotientCyclo_lift (req : ContainsRequired p S) :
    (quotientCyclo u l req).comp ((Y).proj S) = cyclotomic K Ω p := rfl

theorem quotientCyclo_digits (req : ContainsRequired p S) (j : ℕ)
    {ω : (Y).group S →* (ZMod (p^j))ˣ}
    (e : ω.comp ((Y).proj S) = cycloDigits K Ω p j) (g : (Y).group S) :
    (ω g).val = PadicInt.toZModPow j (quotientCyclo u l req g).val := by
  obtain ⟨x,rfl⟩ := ((Y).quotient S).surjective g
  exact congrArg Units.val (DFunLike.congr_fun e x)

#print axioms quotientCyclo_digits
end NewProof.Selmer.Unified
