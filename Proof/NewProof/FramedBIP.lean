module

public import NewProof.FramedFlat
public import NewProof.FramedExtended
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The external local geometric theorem

The definitions spell out the arithmetic hypotheses to be supplied to
Böckle–Iyengar–Paškūnas, §1.4, Corollary 5.4(1) and Theorem 5.6.
The criterion for simple subquotients is that of
MainNumberFiveSecondLocalTheorem433. A representing object, including
its universal property, must already be constructed before applying BIP.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped Padic MonoidAlgebra TensorProduct

def AbsolutelySimpleFactors {L G n : Type} [Field L] [Group G] [Fintype n] [DecidableEq n]
    (β : G →* GL n L) : Prop :=
  let ρ := (Matrix.toLinAlgEquiv' (R := L) (n := n)).toMonoidHom.comp
    ((Units.coeHom (Matrix n n L)).comp β)
  ∀ P Q : Subrepresentation ρ, P < Q →
    let U := P.toSubmodule.comap Q.toSubmodule.subtype
    let τ := Q.toRepresentation.quotient U (fun g _x hx => P.apply_mem_toSubmodule g hx)
    IsSimpleModule L[G] τ.asModule →
    ∀ V : Submodule (AlgebraicClosure L)
        (AlgebraicClosure L ⊗[L] (Q.toSubmodule ⧸ U)),
      (∀ g x, x ∈ V → (τ g).baseChange (AlgebraicClosure L) x ∈ V) → V = ⊥ ∨ V = ⊤

abbrev LocalGalois (F : Type) [Field F] := Gal(AlgebraicClosure F / F)

def CoefficientField (p : ℕ) [Fact p.Prime] (F S : Type) [Field F] [Algebra ℚ_[p] F]
    [CommRing S] : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[p] E) (_ : Module.Finite ℚ_[p] E)
    (_ : Algebra ℤ_[p] E) (_ : IsScalarTower ℤ_[p] ℚ_[p] E),
    Nat.card (F →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] F ∧
    Nonempty (S ≃+* integralClosure ℤ_[p] E)

/-- The assertion used from BIP, restricted to the determinant character
of finite image needed here. The residue fields carry the discrete topology.
The topology on the coefficient DVR is assumed to be maximal-ideal-adic. -/
def BIP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F n : Type) [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Module.Finite ℚ_[p] F] [Fintype n] [DecidableEq n] [Nonempty n]
    (S L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [Field L] [Finite L] [CharP L p],
    CoefficientField p F S → IsAdic (maximalIdeal S) → IsAdicComplete (maximalIdeal S) S →
    ∀ (r : S →+* L) (t : S), Function.Surjective r →
      RingHom.ker r = Ideal.span {t} → Irreducible t →
    ∀ (β : LocalGalois F →* GL n L) (ψ : LocalGalois F →* Sˣ),
      IsLocallyConstant β → AbsolutelySimpleFactors β → IsLocallyConstant ψ →
      GeneralLinearGroup.det.comp β = (Units.map r).comp ψ →
    ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra S B]
      [TopologicalSpace B] [IsTopologicalRing B],
      IsLocalHom (algebraMap S B) → FramedArtinCore433 (R := B) r ψ β →
      FibreGeometry L B t ((Fintype.card n ^ 2 - 1) * (Module.finrank ℚ_[p] F + 1))

#print axioms AbsolutelySimpleFactors
#print axioms BIP
end NewProof.Framed
