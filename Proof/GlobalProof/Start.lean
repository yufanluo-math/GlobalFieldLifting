module

public import GlobalProof.Sources
public import GlobalProof.Anchor
public import GlobalProof.Targets
public import NewProof.TowerTag

@[expose] public section


/-!
# Original local conditions over the initial finite support
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Tower NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
set_option maxHeartbeats 3800000
variable {p r h : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] {π : R}
    {S : Finset (FinPrime K)} {M : Frame K}
open NewProof.Bootstrap
open IsDiscreteValuationRing (addVal)

local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [∀ n : ℕ, Finite (trunc (maximalIdeal R) n)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {B : Parameters R π p r h}

def Anchored (M : Frame K) (B : Parameters R π p r h) (A : Gal(AlgebraicClosure K/K) →* GL ι κ) : Prop :=
  IsLocallyConstant A ∧
  ∃ (Sa S₀ : Finset (FinPrime K)) (δ : Gal(AlgebraicClosure K/K) →* Rˣ)
    (P₀ : Gal(AlgebraicClosure K/K) →* GL ι (trunc 𝔪 h)) (mark : ι → GlobalProof.FF.Branch K),
    Sa.Nonempty ∧ Finite δ.range ∧
    Nonempty (Anchor M.sites Sa S₀ p π B.ht A δ P₀ mark B.zeta (fun _ _ => True))

variable [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [TopologicalSpace D] [CharZero D]
    [IsAdicComplete (maximalIdeal D) D] [IsTopologicalRing D] [T2Space D]
    [∀ n, Finite (trunc (maximalIdeal D) n)]
    [Finite (ResidueField D)] [CharP (ResidueField D) p]
    {k : Type} [Field k] {A : Gal(AlgebraicClosure K/K) →* GL ι k}
    {L : IntermediateField k (AlgebraicClosure k)}


theorem start (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) (tr : Transitive K) (ar : SourceLaw M p)
    (hL : SuitableField p S A L) (ha : IsLocallyConstant A)
    (hs : S.Nonempty) (hu : M.sites.Supported S A) (hq : p = 2 → QuadraticApproximation S)
    (e : DeepMap B D) (hi : IsAdic 𝔪) (hd : IsAdic (maximalIdeal D))
    (t : (ResidueField D)ˣ →* Dˣ) (ht : ∀ x, residue D (t x).val = x.val)
    (h2 : p = 2 → ∃ (ξ : Dˣ) (s a : ℕ), 0 < s ∧ IsPrimitiveRoot ξ.val (2^(s+1)) ∧
      Irreducible (ξ.val-1) ∧ addVal D 2 = a ∧ Fintype.card ι < a)
    (f : ℤ_[p] →+* R) (i₀ : ι) (u : L →+* ResidueField D) :
    let P := (GeneralLinearGroup.map (u.comp (algebraMap k L))).comp A
    Anchored M B (e.high P) := by
  intro P
  obtain ⟨χ,Sa,hc,ho,hne,cp,sP,sχ,cm⟩ :=
    hL.targets M F ha hs hu hq hd t ht h2 u
  have ar' (W : Trunc.Base M.sites (quotient (e.high P) p r) (e.high P)
      (external (e.high P) χ p r) p r h) (eq : W.init = Sa) : Nonempty (Trunc.Sources W) :=
    ar ι κ (e.high P) r h B.exponent _ _ W (eq.symm ▸ hne)
  obtain ⟨S₀,δ,P₀,mark,fd,z⟩ := function_anchor (B:=B) (F:=fun _ _ => True)
    e c tr cp hc sP sχ hi ht ho (by
      intro v h'
      obtain ⟨σ,hl⟩ := cm v h'
      exact ⟨(base v,0),rfl,σ,hl,fun _ _ _ _ => trivial⟩)
    (fun _ _ _ => trivial) ar' f i₀
  exact ⟨cp.comp (GeneralLinearGroup.map e.ext.toRingHom),Sa,S₀,δ,P₀,mark,hne,fd,z⟩

#print axioms start
end GlobalProof.FF
end
