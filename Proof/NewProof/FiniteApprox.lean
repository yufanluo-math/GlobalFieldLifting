module

public import NewProof.FiniteIteration
public import NewProof.FiniteBound

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Proposition 9.4 at any norm (8.1). Uniformity is quantified before
the choice of the final height, even if an additional avoidance set is
specified afterwards. The support is expressed by killing all inertia
outside it on the absolute group. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open NumberField
open IsDiscreteValuationRing (addVal)
open scoped Padic Classical
set_option maxRecDepth 6300
set_option maxHeartbeats 3000000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p e s m N : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} {M : Orientation K} {Sa : Finset (Local.Place K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(Ω/K)
local notation "η" => cycloDigits K Ω p 2

variable [CommGroup D] {ρ : Gal(Ω/K) →* GL ι (ResidueField R)}
    {d : D →* Rˣ} {δ : Gal(Ω/K) →* D} {Q : ℤ_[p]ˣ} {f : ℤ_[p] →+* R}
    {i j : ι} {t : ℤ_[p] → SpecialLinearGroup ι R} {a w h r : ℕ}

open NewProof.Bootstrap
open NewProof.Moving.Number (lowCharacter nu low_eq)
variable [Finite D] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [∀ n : ℕ, Finite (Graded.trunc (maximalIdeal R) n)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)] [TopologicalSpace R]
    {S₀ S : Finset (Local.Place K)} {P₀ : Gal(Ω/K) →* GL ι (Graded.trunc (maximalIdeal R) h)}
    {mark : ι → Branch K Ω} {B : Parameters R π p r h}
    {iv : Inertia.Invariants (M.sites Ω) p}
    (Z : Anchor (M.sites Ω) Sa S₀ p π B.ht ρ (d.comp δ) P₀ mark B.zeta (PadicTag M p π))
local notation "X₀" => M.sites Ω

open LiftingAudit NewProof.Selmer.Number
variable [Algebra ℤ_[p] R] [IsTopologicalRing R] [T2Space R] [CharZero R] [Nonempty ι]
local notation "γ" => Fintype.card ι ^ 2 - 1

variable (p) in
structure Approximation (M : Orientation K) (π : R)
    (ρ : Γ →* GL ι κ) (d : D →* Rˣ) (δ : Γ →* D)
    (plus minus : InfinitePlace K → ℕ) (w a₀ : ℕ)
    (S : Finset (Local.Place K)) (P : Γ →* GL ι (trunc 𝔪 N)) : Prop where
  pos : 1 ≤ N
  req : ContainsRequired p S
  lc : IsLocallyConstant P
  sp : (M.sites Ω).Supported S P
  sd : (M.sites Ω).Supported S δ
  red : ∀ g, GeneralLinearGroup.map (res 𝔪 pos) (P g) = ρ g
  det : ∀ g, GeneralLinearGroup.det (P g) = Units.map (proj 𝔪 N).toMonoidHom (d (δ g))
  full : (Graded.joint ρ (d.comp δ) (cyclotomic K Ω p)).map P = gamma (layerIdeal 𝔪 N) 1
  charts : ∀ v ∈ S, ∃ b, (M.sites Ω).prime b = v ∧
    ∃ U : (M.sites Ω).decomp b →* GL ι R,
      LocalLift ((M.sites Ω).decomp b) P (d.comp δ) U ∧ ∃ a ≤ a₀,
      Nonempty (Family π w a ((kind p plus minus v).rank γ) U)

include Z in
theorem approximation (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (pres : M.Presentations p) (hwild : ∀ v h j, (pres v h j).W.Normal)
    (req : ContainsRequired p Sa) (cheb : Chebotarev (M.sites Ω))
    (ar : Moving.Number.Data (M.sites Ω) Sa (lowCharacter K Ω p) iv)
    (win : Tower.Window p i π h) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hij : i ≠ j) (hd : Function.Injective d) (q : Norm ρ δ Q s e)
    (hw : 0 < w) (size : w+e ≤ s)
    (reg : RegularMatrices (algebraMap ℤ_[p] R) π s e i j Q.val t) :
    ∃ (plus minus : InfinitePlace K → ℕ) (a₀ : ℕ),
      (∀ x, plus x + minus x = Fintype.card ι) ∧ max w (AuxTame.depth s w) ≤ a₀ ∧
      ∀ N ≥ h, ∀ avoid : Finset (Local.Place K),
        ∃ (S : Finset (Local.Place K)) (P : Γ →* GL ι (trunc 𝔪 N)),
          S₀ ⊆ S ∧ (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧
          Approximation p M π ρ d δ plus minus w a₀ S P := by
  obtain ⟨plus,minus,a₀,sign,ha₀,H⟩ :=
    uniform_depth Z E pres hwild req hp hi hw (by omega) hij reg
  refine ⟨plus,minus,a₀,sign,ha₀,?_⟩
  intro N hN avoid
  obtain ⟨S,P,st,out,sd,full⟩ := finite_iteration Z pres req cheb ar win hp hij hd q reg hN avoid
  have req' : ContainsRequired p S :=
    ⟨fun v hv => st.initial (Z.old (req.1 v hv)),fun x => st.initial (Z.old (req.2 x))⟩
  refine ⟨S,P,st.initial,out,B.pos.trans hN,req',st.lc,st.supp,sd,st.res,st.det,full,?_⟩
  intro v hv
  obtain ⟨b,hb,U,hl,hg,hist⟩ := st.centers v hv
  refine ⟨b,hb,U,hl,?_⟩
  rw [← hb]
  exact H b U (center_continuous hi hl) (center_residue hl st.res) hg hist

#print axioms approximation
end NewProof.Number
end
