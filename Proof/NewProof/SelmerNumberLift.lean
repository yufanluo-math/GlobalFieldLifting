module

public import NewProof.SelmerAbsoluteLift
public import NewProof.SelmerNumberArithmetic
public import NewProof.SelmerNumberSeed
public import NewProof.SelmerNumberSupport
public import NewProof.SelmerSignature

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Section 10 on an actual number field

The cohomology premise involves the two Greenberg–Wiles
cardinality identities, local Tate pairings, reciprocity and
compactly supported duality on the actual Galois quotients.
It contains no prime selection, support change or lifting input.
-/

noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain GroundTheory.ProfCoh NewProof.Local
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


def Duality (req : ContainsRequired p S₀) : Prop :=
  ∀ F : A.FixedSeed (places j l) S₀, F.residual = ρ → F.data.seed.d = d →
    F.data.seed.u = cyclotomic K Ω p →
    ∀ B : (places j l).Arithmetic S₀ F.data.seed.u,
    ∃ C : F.Cohomology a₀ B (signature plus minus req), Nonempty C.Tate

variable [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R] [Finite D]
  (M : Orientation K)

theorem number_lift (req : ContainsRequired p S₀) (cheb : Chebotarev (M.sites Ω))
    (tame : PrimaryData M p) (duality : Duality j l S₀ plus minus a₀ ρ d A req)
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
      (∀ g, GeneralLinearGroup.map (residue R) (U g) = ρ g) := by
  obtain ⟨F,hr,hfd,hfu,V⟩ := number_seed j l M S₀ (kind p plus minus) a₀ ρ d A P req
    δinj lc hd res det full sp sd charts
  have hB : Nonempty ((places j l).Arithmetic S₀ F.data.seed.u) := by
    rw [hfu]
    exact ⟨arithmetic j l tame req cheb⟩
  obtain ⟨B⟩ := hB
  obtain ⟨C,⟨t⟩⟩ := duality F hr hfd hfu B
  obtain ⟨S,sub,_,U,cont,un,det',res'⟩ := Triples.Setup.FixedSeed.from_initial C t depth prec
    (fun v h => Classical.choice (V v h))
  have hS := supported j l M un
  rw [hfd] at det'
  rw [hr] at res'
  exact ⟨S,sub,U,cont,hS,fun i' => finite_ramification i' M hS,det',res'⟩

#print axioms number_lift
end NewProof.Selmer.Number
