module

public import NewProof.SelmerNumberLaws

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The lift on a single Galois group G_{K,S}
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
variable [IsAdicComplete (principalAdicIdeal π) R] [Finite D]
  [T2Space R] (M : Orientation K)

include Laws in
theorem quotient_lift (req : ContainsRequired p S₀) (cheb : Chebotarev (M.sites Ω))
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
    ∃ S : Finset (Place K), S₀ ⊆ S ∧ ∃ U : (places j l).group S →* GL n R,
      Continuous U ∧
      (∀ g, GeneralLinearGroup.det (U ((places j l).proj S g)) = δ (d g)) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U ((places j l).proj S g)) = ρ g) := by
  obtain ⟨S,sub,U,cU,sU,_,dU,rU⟩ := global_lift j l S₀ plus minus a₀ ρ d A P Laws M
    req cheb T hw depth prec δinj lc hd res det full sp sd charts
  have hu : (places j l).Supported S U := by
    rintro (v|w) hv x hx
    · exact sU (Branch.finite v (j v) 0) hv _ ⟨x,hx,rfl⟩
    · exact sU (Branch.infinite w (l w)) hv _ ⟨x,rfl⟩
  have closed : IsClosed (U.ker : Set Gal(Ω/K)) := isClosed_singleton.preimage cU
  exact ⟨S,sub,(places j l).descend S U closed hu,(places j l).descend_cont S U closed cU hu,dU,rU⟩

#print axioms quotient_lift
end NewProof.Selmer.Number
