module

public import NewProof.SelmerLawTate
public import NewProof.SelmerNumberLift
public import NewProof.SelmerNumberPrimary

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Number field lifting from the ordinary arithmetic laws

The global arithmetic laws depend on the ground field, allowed
support, coefficient ring and embeddings. They are independent
of the specific representation, its rank, its seed and its charts.
-/

noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain NewProof.Local
set_option maxRecDepth 9500
set_option maxHeartbeats 660000
set_option synthInstance.maxHeartbeats 70000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
open Matrix LiftingAudit IsLocalRing
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]
  {δ : D →* Rˣ} {π : R} {i c : n}
variable (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)

variable [DecidableEq (Place K)] [IsTopologicalRing R] [DiscreteTopology D]
  [Finite (ResidueField R)]
local notation "𝔪" => maximalIdeal R

variable (S₀ : Finset (Place K)) (plus minus : InfinitePlace K → ℕ) (a₀ : ℕ)
  (ρ : Gal(Ω/K) →* GL n (ResidueField R)) (d : Gal(Ω/K) →* D)
  (A : Triples.Setup δ (ρ.prod (d.prod (cyclotomic K Ω p))).range π i c)
  (P : Gal(Ω/K) →* GL n (Graded.trunc (maximalIdeal R) A.N))

variable [CharP (ResidueField R) p]
  (Laws : Standard.Laws (places j l) S₀ (cyclotomic K Ω p) π)

include Laws in
theorem duality_of_laws (req : ContainsRequired p S₀) :
    Duality j l S₀ plus minus a₀ ρ d A req := by
  intro F _ _ hu B
  have h : Nonempty (Standard.Laws (places j l) S₀ F.data.seed.u π) := by
    rw [hu]
    exact ⟨Laws⟩
  obtain ⟨H⟩ := h
  exact Triples.Setup.FixedSeed.from_laws B (signature plus minus req) H

variable [IsAdicComplete (principalAdicIdeal π) R] [Finite D] (M : Orientation K)

include Laws in
theorem global_lift (req : ContainsRequired p S₀) (cheb : Chebotarev (M.sites Ω))
    (T : M.Presentations p) (hw : ∀ v h j, (T v h j).W.Normal)
    (depth : A.tameDepth ≤ a₀) (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (δinj : Function.Injective δ) (lc : IsLocallyConstant P) (hd : Continuous d)
    (res : ∀ g, GeneralLinearGroup.map (Graded.res 𝔪 A.positive) (P g) = ρ g)
    (det : ∀ g, GeneralLinearGroup.det (P g) =
      Units.map (Graded.proj 𝔪 A.N).toMonoidHom (δ (d g)))
    (full : (Graded.joint ρ (δ.comp d) (cyclotomic K Ω p)).map P =
      Graded.gamma (Graded.layerIdeal 𝔪 A.N) 1)
    (sp : (M.sites Ω).Supported S₀ P) (sd : (M.sites Ω).Supported S₀ d)
    (charts : ∀ v ∈ S₀, ∃ b, (M.sites Ω).prime b = v ∧
      ∃ U : (M.sites Ω).decomp b →* GL n R,
        Mixed.LocalLift ((M.sites Ω).decomp b) P (δ.comp d) U ∧ ∃ a ≤ a₀,
        Nonempty (Local.Family π (2*A.W-1) a ((kind p plus minus v).rank (Fintype.card n ^ 2 - 1)) U)) :
    ∃ S : Finset (Place K), S₀ ⊆ S ∧ ∃ U : Gal(Ω/K) →* GL n R,
      Continuous U ∧ (M.sites Ω).Supported S U ∧
      (∀ j' : ∀ v : FinPlace K, FinEmbedding Ω v, (ramification j' U).Finite) ∧
      (∀ g, GeneralLinearGroup.det (U g) = δ (d g)) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U g) = ρ g) :=
  number_lift j l S₀ plus minus a₀ ρ d A P M req cheb (primary T hw)
    (duality_of_laws j l S₀ plus minus a₀ ρ d A Laws req) depth prec
    δinj lc hd res det full sp sd charts

#print axioms duality_of_laws
#print axioms global_lift
end NewProof.Selmer.Number
