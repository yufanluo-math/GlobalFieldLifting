module

public import NewProof.TowerTag

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! From the common low-level lifts to the anchor of the finite-height
argument, including the exact support required by the arithmetic lemmas. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Tower NewProof.Framed NewProof.Local IsLocalRing
open NumberField GroundTheory.ProfCoh NewProof.Selmer.Number NewProof.Mixed NewProof.Graded
open scoped Padic Classical
set_option maxRecDepth 5800
set_option maxHeartbeats 3800000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p r h : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {S : Finset (FinPlace K)} {Sa : Finset (Local.Place K)}
    {M : Orientation K} {j : ∀ v : FinPlace K, FinEmbedding Ω v}
    {l : ∀ w : InfinitePlace K, InfEmbedding Ω w}

open NewProof.Bootstrap
open IsDiscreteValuationRing (addVal)

local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [∀ n : ℕ, Finite (trunc (maximalIdeal R) n)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {B : Parameters R π p r h}

def SourceLaw (M : Orientation K) (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (I k : Type) [Fintype I] [DecidableEq I] [Field k] [Finite k] [CharP k p]
    (ρ : Gal(Ω/K) →* GL I k) (r h : ℕ) (_ : 3 ≤ r)
    (E : Type) [CommGroup E] [Finite E] (χ : Gal(Ω/K) →* E)
    (W : Trunc.Base (M.sites Ω) (quotient ρ p r) ρ χ p r h),
    ContainsRequired p W.init → Nonempty (Trunc.Sources W)

def Anchored (M : Orientation K) (B : Parameters R π p r h) (A : Gal(Ω/K) →* GL ι κ) : Prop :=
  IsLocallyConstant A ∧
  ∃ (Sa S₀ : Finset (Local.Place K)) (δ : Gal(Ω/K) →* Rˣ)
    (P₀ : Gal(Ω/K) →* GL ι (trunc 𝔪 h)) (mark : ι → Branch K Ω),
    ContainsRequired p Sa ∧ Finite δ.range ∧
    Nonempty (Anchor (M.sites Ω) Sa S₀ p π B.ht A δ P₀ mark B.zeta (PadicTag M p π))

variable [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [TopologicalSpace D] [CharZero D]
    [IsAdicComplete (maximalIdeal D) D] [IsTopologicalRing D] [T2Space D]
    [∀ n, Finite (trunc (maximalIdeal D) n)]
    [Finite (ResidueField D)] [CharP (ResidueField D) p]
    {k : Type} [Field k] {A : Gal(Ω/K) →* GL ι k}
    {L : IntermediateField k (AlgebraicClosure k)}

theorem start (pres : M.Presentations p) (ar : SourceLaw M Ω p)
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (hL : SuitableField p S j A L) (ha : IsLocallyConstant A)
    (hu : ramification j A ⊆ (S : Set (FinPlace K))) (hall : ∀ v, Above p v → v ∈ S)
    (e : DeepMap B D) (hp : Irreducible π) (hi : IsAdic 𝔪) (hd : IsAdic (maximalIdeal D))
    (t : (ResidueField D)ˣ →* Dˣ) (ht : ∀ x, residue D (t x).val = x.val)
    (h2 : p = 2 → ∃ (ξ : Dˣ) (s a : ℕ), 0 < s ∧ IsPrimitiveRoot ξ.val (2^(s+1)) ∧
      Irreducible (ξ.val-1) ∧ addVal D 2 = a ∧ Fintype.card ι < a)
    (f : ℤ_[p] →+* R) (i₀ : ι) (u : L →+* ResidueField D) :
    let P := (GeneralLinearGroup.map (u.comp (algebraMap k L))).comp A
    (∀ v : S, Above p v.val → ∃ U, LiftAt P (t.comp (GeneralLinearGroup.det.comp P))
      (atFin (j v.val)) U ∧ promise e.g π v U) → Anchored M B (e.high P) := by
  intro P hv
  obtain ⟨χ,hc,ho,_,hs,cp,sP,sχ,cm⟩ :=
    M.targets j hL l ha hu hall hd t ht h2 u (promise e.g π)
      (fun v h' => by obtain ⟨U,ht',hu'⟩ := hv v h'; exact ⟨U,hu',ht'⟩)
  let Sa := allPlaces (enlarged S j hc)
  have ar' (W : Trunc.Base (M.sites Ω) (quotient (e.high P) p r) (e.high P)
      (external (e.high P) χ p r) p r h) (eq : W.init = Sa) : Nonempty (Trunc.Sources W) :=
    ar ι κ (e.high P) r h B.exponent _ _ W (eq.symm ▸ hs)
  have aux (b : Branch K Ω) (out : (M.sites Ω).prime b ∉ Sa) (V) :
      PadicTag (ι:=ι) M p π b V := by
    intro x he hx
    exact (out (he.symm ▸ hs.1 x hx)).elim
  obtain ⟨S₀,δ,P₀,mark,fd,z⟩ := number_anchor (B:=B) (F:=PadicTag M p π)
    e pres hs cp hc sP sχ hi ht ho (by
      intro v h'
      obtain ⟨σ,tag,hl⟩ := cm v h'
      exact ⟨_,chosen_prime M j l v,σ,hl,fun C _ V he =>
        promised hp hall e.g v σ tag C V he⟩) aux ar' f i₀
  exact ⟨cp.comp (GeneralLinearGroup.map e.ext.toRingHom),Sa,S₀,δ,P₀,mark,hs,fd,z⟩

#print axioms start
end NewProof.Number
end
