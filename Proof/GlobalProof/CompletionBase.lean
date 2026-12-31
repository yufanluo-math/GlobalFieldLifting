module

public import GlobalProof.CGPlaces
public import ActualAdicLocalField

@[expose] public section


/-!
# The completion at a nontrivial valuation ring of a global function field

Work over the valuation ring itself. Its maximal ideal is a height-one
prime, so the existing adic completion construction applies, including at
the primes over infinity of a rational function field.
-/
noncomputable section
namespace GlobalProof.FF
open ValuativeRel IsLocalRing IsDedekindDomain GroundTheory.Global
open IsDedekindDomain.HeightOneSpectrum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 85000
variable {K : Type} [Field K]

/-- A dense embedding inducing the specified valuation ring, together
with the induced isomorphism of residue fields. -/
structure CompletionBase (v : FinPrime K) where
  F : Type
  [fieldF : Field F]
  [rel : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  i : K →+* F
  dense : DenseRange i
  comap : (ValuativeRel.valuation F).valuationSubring.comap i = v.val
  residue : ResidueField v.val ≃+* 𝓀[F]
  compatible : ∀ (x : v.val) (y : 𝒪[F]), (y : F) = i (x : K) →
    residue (IsLocalRing.residue v.val x) = IsLocalRing.residue 𝒪[F] y

attribute [instance] CompletionBase.fieldF CompletionBase.rel CompletionBase.topology
  CompletionBase.localField

namespace CompletionBase
variable (v : FinPrime K)

def prime [IsDiscreteValuationRing v.val] : HeightOneSpectrum v.val :=
  ⟨maximalIdeal v.val, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField (maximalIdeal.isMaximal v.val)
      (IsDiscreteValuationRing.not_isField v.val)⟩

theorem prime_valuation [IsDiscreteValuationRing v.val] :
    ((prime v).valuation K).valuationSubring = v.val := by
  symm
  apply ValuationSubring.eq_of_le_of_ne_top
  · intro x hx
    exact (prime v).valuation_le_one (K:=K) (⟨x,hx⟩ : v.val)
  · simp only [ne_eq,Valuation.valuationSubring_eq_top_iff,not_not]
    infer_instance

variable [IsDiscreteValuationRing v.val]
local notation "Kv" => adicCompletion K (prime v)
local notation "Ov" => adicCompletionIntegers K (prime v)

def integers : Ov ≃+* 𝒪[Kv] where
  toFun x := ⟨x.val,(mem_valuationInteger_iff (prime v) _).mpr x.property⟩
  invFun y := ⟨y.val,(mem_valuationInteger_iff (prime v) _).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def residueEquiv : ResidueField v.val ≃+* 𝓀[Kv] :=
  (GroundTheory.Global.residueFieldEquiv (K:=K) (prime v)).trans
    (ResidueField.mapEquiv (integers v))

theorem completion_local [Finite (ResidueField v.val)] :
    IsNonarchimedeanLocalField Kv := by
  let : Finite (ResidueField Ov) := Finite.of_equiv (ResidueField v.val)
    (GroundTheory.Global.residueFieldEquiv (K:=K) (prime v)).toEquiv
  exact LiftingAudit.ActualAdicLocalField.isNonarchimedeanLocalField K (prime v)

theorem completion_comap :
    (ValuativeRel.valuation Kv).valuationSubring.comap (algebraMap K Kv) = v.val := by
  apply ValuationSubring.ext
  intro x
  rw [ValuationSubring.mem_comap]
  change algebraMap K Kv x ∈ 𝒪[Kv] ↔ x ∈ v.val
  rw [mem_valuationInteger_iff,mem_adicCompletionIntegers]
  change Valued.v (x : Kv) ≤ 1 ↔ x ∈ v.val
  rw [valuedAdicCompletion_eq_valuation',← Valuation.mem_valuationSubring_iff,prime_valuation]

theorem residue_compatible (x : v.val) (y : 𝒪[Kv]) (h : (y:Kv) = algebraMap K Kv (x:K)) :
    residueEquiv v (IsLocalRing.residue v.val x) = IsLocalRing.residue 𝒪[Kv] y := by
  let z := algebraMap v.val Ov x
  have he : integers v z = y := by
    apply Subtype.ext
    rw [h]
    rfl
  rw [← he]
  let : IsLocalHom (integers v).toRingHom := (integers v).surjective.isLocalHom
  exact ResidueField.map_residue (integers v).toRingHom z

def ofDVR [Finite (ResidueField v.val)] : CompletionBase v where
  F := Kv
  localField := completion_local v
  i := algebraMap K Kv
  dense := denseRange_algebraMap (K:=K) (prime v)
  comap := completion_comap v
  residue := residueEquiv v
  compatible := residue_compatible v

omit [IsDiscreteValuationRing v.val] in
def atPrime (C : Type) [Field C] [Finite C] [Algebra (RatFunc C) K]
    [FunctionField C K] (u : FinPrime K) : CompletionBase u := by
  let : IsDiscreteValuationRing u.val := GlobalProof.dvr_prime C u
  let : Finite (ResidueField u.val) := GlobalProof.finite_residue C u
  exact ofDVR u

#print axioms atPrime
#print axioms residue_compatible
#print axioms completion_comap
end CompletionBase
end GlobalProof.FF
end
