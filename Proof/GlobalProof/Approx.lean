module

public import GlobalProof.Iteration
public import GlobalProof.Bound
public import NewProof.FiniteProperty

@[expose] public section


/-!
# All finite heights with one bound on the local families
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
open NewProof.Number (Norm norm_restrict norm_extend)
open IsDiscreteValuationRing (addVal)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {p e s m N : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} {M : Frame K} {Sa : Finset (FinPrime K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "η" => cycloDigits K Ω p 2

variable [CommGroup D] {ρ : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField R)}
    {d : D →* Rˣ} {δ : Gal(AlgebraicClosure K/K) →* D} {Q : ℤ_[p]ˣ} {f : ℤ_[p] →+* R}
    {i j : ι} {t : ℤ_[p] → SpecialLinearGroup ι R} {a w h r : ℕ}

open NewProof.Bootstrap
open NewProof.Moving.Number (lowCharacter nu low_eq)
variable [Finite D] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [∀ n : ℕ, Finite (Graded.trunc (maximalIdeal R) n)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)] [TopologicalSpace R]
    {S₀ S : Finset (FinPrime K)} {P₀ : Gal(AlgebraicClosure K/K) →* GL ι (Graded.trunc (maximalIdeal R) h)}
    {mark : ι → GlobalProof.FF.Branch K} {B : Parameters R π p r h}
    {iv : Inertia.Invariants M.sites p}
    (Z : Anchor M.sites Sa S₀ p π B.ht ρ (d.comp δ) P₀ mark B.zeta (fun _ _ => True))
local notation "X₀" => M.sites

open LiftingAudit
variable [Algebra ℤ_[p] R] [IsTopologicalRing R] [T2Space R] [CharZero R] [Nonempty ι]
local notation "γ" => Fintype.card ι ^ 2 - 1

variable (p) in
structure Approximation (M : Frame K) (π : R)
    (ρ : Γ →* GL ι κ) (d : D →* Rˣ) (δ : Γ →* D)
    (w a₀ : ℕ)
    (S : Finset (FinPrime K)) (P : Γ →* GL ι (trunc 𝔪 N)) : Prop where
  pos : 1 ≤ N
  req : S.Nonempty
  lc : IsLocallyConstant P
  sp : M.sites.Supported S P
  sd : M.sites.Supported S δ
  red : ∀ g, GeneralLinearGroup.map (res 𝔪 pos) (P g) = ρ g
  det : ∀ g, GeneralLinearGroup.det (P g) = Units.map (proj 𝔪 N).toMonoidHom (d (δ g))
  full : (Graded.joint ρ (d.comp δ) (cyclotomic K Ω p)).map P = gamma (layerIdeal 𝔪 N) 1
  charts : ∀ v ∈ S, ∃ b, M.sites.prime b = v ∧
    ∃ U : M.sites.decomp b →* GL ι R,
      LocalLift (M.sites.decomp b) P (d.comp δ) U ∧ ∃ a ≤ a₀,
      Nonempty (Family π w a γ U)

include Z in
theorem approximation (c : Cross K p) (tr : Transitive K)
    (req : Sa.Nonempty) (cheb : Chebotarev M.sites)
    (ar : Moving.Number.Data M.sites Sa (lowCharacter K Ω p) iv)
    (win : Tower.Window p i π h) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hij : i ≠ j) (hd : Function.Injective d) (q : Norm ρ δ Q s e)
    (hw : 0 < w) (size : w+e ≤ s)
    (reg : RegularMatrices (algebraMap ℤ_[p] R) π s e i j Q.val t) :
    ∃ (a₀ : ℕ), max w (AuxTame.depth s w) ≤ a₀ ∧
      ∀ N ≥ h, ∀ avoid : Finset (FinPrime K),
        ∃ (S : Finset (FinPrime K)) (P : Γ →* GL ι (trunc 𝔪 N)),
          S₀ ⊆ S ∧ (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧
          Approximation p M π ρ d δ w a₀ S P := by
  obtain ⟨a₀,ha₀,H⟩ :=
    uniform_depth Z c hp hi hw (by omega) hij reg
  refine ⟨a₀,ha₀,?_⟩
  intro N hN avoid
  obtain ⟨S,P,st,out,sd,full⟩ := finite_iteration Z c tr cheb ar win hp hij hd q reg hN avoid
  have req' : S.Nonempty := req.mono (fun _ hv => st.initial (Z.old hv))
  refine ⟨S,P,st.initial,out,B.pos.trans hN,req',st.lc,st.supp,sd,st.res,st.det,full,?_⟩
  intro v hv
  obtain ⟨b,hb,U,hl,hg,hist⟩ := st.centers v hv
  refine ⟨b,hb,U,hl,?_⟩
  exact H b U (NewProof.Number.center_continuous hi hl) (NewProof.Number.center_residue hl st.res) hg hist

#print axioms approximation
end GlobalProof.FF
end
