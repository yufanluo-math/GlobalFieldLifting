module

public import NewProof.SelmerUnifiedTraceIdentity

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Surjectivity of the temporary-prime transpose from the one compact pairing

Surjectivity follows by representing each character under the common
perfect pairing, then using the trace identity on representatives.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open scoped Classical
variable (O : Orientation K)
local notation "X" => O.sites Ω

open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Moving.Number
variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (ν : BrauerInvariant K) {I : Type} [Fintype I] (t : I → Branch K Ω)
local notation "Y" => places u l
local notation "U" => Inertia.places (O.sites Ω) t
local notation "Q" => Places.group (places u l) (Inertia.places (O.sites Ω) t)
local notation "π" => Places.proj (places u l) (Inertia.places (O.sites Ω) t)
local notation "H" => number_quotient O u l (Inertia.places (O.sites Ω) t)
local notation "L" => placeMap (O.sites Ω) t (Places.proj (places u l) (Inertia.places (O.sites Ω) t))

variable (dt : (O.sites Ω).Distinct t) (req : ContainsRequired p (Inertia.places (O.sites Ω) t))
  {Γ M : Type} [Group Γ] {j : ℕ} [AddCommGroup M] [Module (ZMod (p^j)) M] [Finite M]
  [TopologicalSpace M] [DiscreteTopology M]
  {σ : (places u l).group (Inertia.places (O.sites Ω) t) →* Γ}
  (ρ : Γ →* (M ≃ₗ[ZMod (p^j)] M)) (χ : Γ →* (ZMod (p^j))ˣ) (lc : IsLocallyConstant σ)
  (eq : ∀ g, (χ (σ g)).val = PadicInt.toZModPow j (quotientCyclo u l req g).val)
  {ζ : Ω} (hz : IsPrimitiveRoot ζ (p^j))
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod (p^j)) M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "A" => ZMod (p^j)
local notation "ω" => MonoidHom.comp χ (MonoidHom.comp σ
  (Places.proj (places u l) (Inertia.places (O.sites Ω) t)))
local notation "T₀" => primal ρ lc
local notation "D₀" => cartier σ ρ χ lc
local notation "E₀" => twistedDual ρ χ lc (quotientCyclo u l req) eq
local notation "P₀" => branches O u l t dt
local notation "Z" => ordinaryZ (number_quotient O u l (Inertia.places (O.sites Ω) t)) ρ lc
variable (act : ActsOnRoots (χ.comp (σ.comp ((places u l).proj (Inertia.places (O.sites Ω) t)))))
open GroundTheory.ProfCoh
local notation "J₀" => invariants O act hz ν

theorem character_surjective {Q₁ R : Type} [Group Q₁] [TopologicalSpace Q₁] [CommRing R]
    {V F : Type} [AddZeroClass F] (f : V → F) (hf : Function.Surjective f)
    (D : Action R Q₁)
    (c : F →+ D.H1 →+ RationalCircle) (h : Function.Bijective c.flip)
    (d : D.H1 →+ F →+ QZ)
    (eq' : ∀ x y, QZ.toAddCircle (d (D.cl y) (f x)) = c (f x) (D.cl y)) :
    Function.Surjective d := by
  intro z
  obtain ⟨w,hw⟩ := h.2 (QZ.toAddCircle.toAddMonoidHom.comp z)
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective w
  refine ⟨D.cl y,?_⟩
  apply AddMonoidHom.ext
  intro a
  obtain ⟨x,rfl⟩ := hf a
  apply QZ.toAddCircle.injective
  exact (eq' x y).trans (DFunLike.congr_fun hw _)

theorem transpose_surjective
    (W : LimPair u l ν L (H).place_continuous P₀ T₀ D₀ (continuousAction ρ lc) E₀ hz)
    (T : TraceInputs X ω (extended J₀) t) :
    Function.Surjective ((H).transpose (ρ := ρ) lc T) :=
  character_surjective (F := ordinaryH H ρ lc) (diff H ρ lc).range.mkQ
    (diff H ρ lc).range.mkQ_surjective D₀ W.pair W.perfect ((H).transpose (ρ := ρ) lc T)
    (trace_identity O u l ν t dt req ρ χ lc eq hz act W T)

#print axioms transpose_surjective
end NewProof.Selmer.Unified
