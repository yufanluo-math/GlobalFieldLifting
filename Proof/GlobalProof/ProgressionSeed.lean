module

public import GlobalProof.ProgressionIteration
public import GlobalProof.FrobFamilyRegular
public import GlobalProof.Exact

@[expose] public section


/-!
# Proposition 9.4 with the geometric progression from Lemma 8.1

The arguments below use the same finite quotients, partial lifts and
restriction maps as the number-field proof. In the lifting step we impose
the lower and upper bounds separately on the differences of eigenvalues.
The upper bound enters only in the uniform depth of the local families.
-/

-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open NewProof.Number (Norm wide wide_lc wide_ker)
open IsDiscreteValuationRing (addVal)
open scoped Padic
open NewProof.Moving.Number (lowCharacter nu low_eq)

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
    [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {S₀ S : Finset (FinPrime K)} {P₀ : Gal(AlgebraicClosure K/K) →* GL ι (Graded.trunc (maximalIdeal R) h)}
    {mark : ι → GlobalProof.FF.Branch K} {B : Parameters R π p r h}
    {iv : Inertia.Invariants M.sites p}
    (Z : Anchor M.sites Sa S₀ p π B.ht ρ (d.comp δ) P₀ mark B.zeta (fun _ _ => True))
local notation "X₀" => M.sites

omit [Finite (ResidueField R)] [CharP (ResidueField R) p] in
theorem finite_iteration_interval
    (cross : Cross K p) (tr : Transitive K)
    (cheb : Chebotarev M.sites)
    (ar : Moving.Number.Data M.sites Sa (lowCharacter K Ω p) iv)
    (win : Tower.Window p i π h) (hp : Irreducible π) (hij : i ≠ j)
    (hd : Function.Injective d) (q : Norm ρ δ Q s e)
    (reg : GlobalProof.FF.TameBounds.Matrices f π s e i j Q.val t)
    (hN : h ≤ N) (avoid : Finset (FinPrime K)) :
    ∃ (S : Finset (FinPrime K)) (C : Γ →* GL ι (trunc 𝔪 N)),
      Stage X₀ S₀ S C ρ (d.comp δ) P₀ B.ht mark B.zeta
        (Z.tracked norm s hij (f Q.val) t) ∧
      (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧ M.sites.Supported S δ ∧
      (Graded.joint ρ (d.comp δ) (cyclotomic K Ω p)).map C = gamma (layerIdeal 𝔪 N) 1 := by
  obtain ⟨L,lf,ln,lc,lt,ldt,w,t',b,c,u,hu,hpow,hw,hh,hbc,hb⟩ := win
  let : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
  let m := max (N+e) (max (s+1) (3*e))
  have hms : s < m := by unfold m; omega
  have hmn : N+e ≤ m := le_max_left _ _
  have hme : 3*e ≤ m := by unfold m; omega
  have he := q.height B hp
  have hq := q.size
  have hp' : (p:R) ∈ 𝔪 := Ideal.pow_le_self (Nat.ne_of_gt B.pos) B.ram
  have fields := at_quotients cross tr cheb ar
  let : CompactSpace Γ := ag_compact K
  obtain ⟨S,C,st,out,sd,full⟩ := Temporary.iterate_interval (ε:=wide K Ω m f) Z hij hb hw hbc hh
    hpow hN hms hmn hp q.ram (by omega) (by omega) u hu B.val B.pow hd
    (wide_lc f hp') (wide_supported M cross) (wide_ker f hp q.pos q.ram hme)
    (cyclo_lc 2) (M.supported_high cross Sa 2) norm (fun b _ => M.primeData b cross)
    (wide_frob f cross) (small_frob cross) (small_literature ar) fields (q.goal m d f) reg avoid
  exact ⟨S,C,st,out,sd,full _ (M.cyclotomic_supported cross Sa)⟩

#print axioms finite_iteration_interval
end GlobalProof.FF
end

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
variable {p r h w : ℕ} {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {Sa : Finset (FinPrime K)} {M : Frame K}
variable [CharZero R] [T2Space R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [Nonempty ι]
local notation "X₀" => M.sites
local notation "κ" => ResidueField R
local notation "𝔪" => maximalIdeal R
local notation "γ" => Fintype.card ι ^ 2 - 1

variable {S₀ : Finset (FinPrime K)} {P₀ : Gal(AlgebraicClosure K/K) →* GL ι (trunc (maximalIdeal R) h)}
    {δ : Gal(AlgebraicClosure K/K) →* Rˣ} {mark : ι → GlobalProof.FF.Branch K} {z : Rˣ}
    {b : GlobalProof.FF.Branch K}

variable [Fact p.Prime] [CharP (ResidueField R) p] [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {ρ : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField R)} {hh : 2 ≤ h}
    (Z : Anchor M.sites Sa S₀ p π hh ρ δ P₀ mark z (fun _ _ => True))
    {N : ℕ} {P : Gal(AlgebraicClosure K/K) →* GL ι (trunc (maximalIdeal R) N)}

open LiftingAudit
variable [Algebra ℤ_[p] R] {i j' : ι} {s e : ℕ} {Q : ℤ_[p]}
    {t : ℤ_[p] → SpecialLinearGroup ι R}

theorem uniform_depth_interval (c : Cross K p) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hw : 0 < w) (hd : w ≤ s-e) (hij : i ≠ j')
    (reg : GlobalProof.FF.TameBounds.Matrices (algebraMap ℤ_[p] R) π s e i j' Q t) :
    ∃ (a₀ : ℕ), max w (AuxTame.depth s w) ≤ a₀ ∧
      ∀ b : GlobalProof.FF.Branch K, ∀ σ : M.sites.decomp b →* GL ι R,
        Continuous σ → (∀ g, GeneralLinearGroup.map (residue R) (σ g) = ρ g) →
        MarkedAt M.sites b 𝔪 mark z σ →
        Z.tracked norm s hij (algebraMap ℤ_[p] R Q) t b σ →
        ∃ d ≤ a₀, Nonempty (Family π w d γ σ) := by
  have he : principalAdicIdeal π = 𝔪 := hp.maximalIdeal_eq.symm
  let : IsAdicComplete (principalAdicIdeal π) R := he.symm ▸ ‹IsAdicComplete 𝔪 R›
  have ad : IsAdic (principalAdicIdeal π) := he.symm ▸ hi
  obtain ⟨u,F⟩ := originals_uniform Z.chosen hp hi w
  obtain ⟨u',F'⟩ := marked_uniform Z c hp hi w
  let t₀ := AuxTame.depth (s + TameBounds.maxGap R (Fintype.card ι)) w
  let a₀ := max (max u u') (max (max w (AuxTame.depth s w)) t₀)
  refine ⟨a₀,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  intro b σ hc hρ hg hist
  rcases hist with ⟨l,rfl⟩ | old | ⟨_,T,hr⟩
  · obtain ⟨d,h',H⟩ := F' l σ hc hρ (hg l rfl).2
    exact ⟨d,h'.trans ((le_max_right _ _).trans (le_max_left _ _)),H⟩
  · obtain ⟨d,h',H⟩ := F b σ old
    exact ⟨d,h'.trans ((le_max_left _ _).trans (le_max_left _ _)),H⟩
  · exact ⟨t₀,(le_max_right _ _).trans (le_max_right _ _),
      TameBounds.regular_family_curve b hp ad hw hd hij reg T σ hc hr⟩

#print axioms uniform_depth_interval
end GlobalProof.FF
end

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
open NewProof.Number (Norm norm_restrict norm_extend)
open IsDiscreteValuationRing (addVal)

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

include Z in
theorem approximation_interval (c : Cross K p) (tr : Transitive K)
    (req : Sa.Nonempty) (cheb : Chebotarev M.sites)
    (ar : Moving.Number.Data M.sites Sa (lowCharacter K Ω p) iv)
    (win : Tower.Window p i π h) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hij : i ≠ j) (hd : Function.Injective d) (q : Norm ρ δ Q s e)
    (hw : 0 < w) (size : w+e ≤ s)
    (reg : GlobalProof.FF.TameBounds.Matrices (algebraMap ℤ_[p] R) π s e i j Q.val t) :
    ∃ (a₀ : ℕ), max w (AuxTame.depth s w) ≤ a₀ ∧
      ∀ N ≥ h, ∀ avoid : Finset (FinPrime K),
        ∃ (S : Finset (FinPrime K)) (P : Γ →* GL ι (trunc 𝔪 N)),
          S₀ ⊆ S ∧ (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧
          Approximation p M π ρ d δ w a₀ S P := by
  obtain ⟨a₀,ha₀,H⟩ :=
    uniform_depth_interval Z c hp hi hw (by omega) hij reg
  refine ⟨a₀,ha₀,?_⟩
  intro N hN avoid
  obtain ⟨S,P,st,out,sd,full⟩ := finite_iteration_interval Z c tr cheb ar win hp hij hd q reg hN avoid
  have req' : S.Nonempty := req.mono (fun _ hv => st.initial (Z.old hv))
  refine ⟨S,P,st.initial,out,B.pos.trans hN,req',st.lc,st.supp,sd,st.res,st.det,full,?_⟩
  intro v hv
  obtain ⟨b,hb,U,hl,hg,hist⟩ := st.centers v hv
  refine ⟨b,hb,U,hl,?_⟩
  exact H b U (NewProof.Number.center_continuous hi hl) (NewProof.Number.center_residue hl st.res) hg hist

#print axioms approximation_interval
end GlobalProof.FF
end

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
open NewProof.Number (Norm norm_restrict norm_extend)
open IsDiscreteValuationRing (addVal)

variable {p n e s w h r N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R]
    {M : Frame K} {π : R} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ} {Q : ℤ_[p]ˣ} {S : Finset (FinPrime K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "X₀" => M.sites

open LiftingAudit LiftingCharZero.PadicFixedDeterminant NewProof.Bootstrap

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalRing R] [T2Space R] [CharZero R]
    [Algebra ℤ_[p] R]

variable [Module (ZMod p) (R ⧸ maximalIdeal R)] {B : Parameters R π p r h}

theorem anchored_uniform_interval (c : Cross K p) {tr : Transitive K}
    (C : FrobeniusClasses K) (du : DualityInput M tr p)
    (hn : 2 ≤ n)
    (win : Tower.Window p (⟨0,by omega⟩ : Fin n) π h) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (a : Anchored M B ρ) : ∃ χ, Uniform p M π ρ χ := by
  obtain ⟨ha,Sa,S₀,δ,P₀,mark,req,fd,⟨Z⟩⟩ := a
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let : ∀ n, Finite (trunc 𝔪 n) := fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  obtain ⟨iv,ar⟩ := du.low c req
  refine ⟨δ,ha,Z.ct,fd,?_,?_⟩
  · intro g
    refine Eq.trans ?_ (congrArg GeneralLinearGroup.det (Z.res g))
    refine Eq.trans ?_ (GeneralLinearGroup.map_det (res 𝔪 B.pos) (P₀ g)).symm
    exact congrArg (Units.map (res 𝔪 B.pos).toMonoidHom) (Z.det g).symm
  intro w hw s e Q div q size
  have val : addVal R (algebraMap ℤ_[p] R (p : ℤ_[p])) = e := by rw [map_natCast,q.ram]
  have ht := TameBounds.lemma_8_1_matrices hn
    (algebraMap ℤ_[p] R) q.pos val hp q.size div
  unfold FrobFamily.baseNorm at ht
  rw [← q.base] at ht
  have dist : (⟨0,by omega⟩:Fin n) ≠ ⟨1,by omega⟩ := by simp
  obtain ⟨a₀,bound,all⟩ :=
    approximation_interval (d:=δ.range.subtype) (δ:=δ.rangeRestrict) Z c tr req
      (M.chebotarev C) ar win hp hi dist Subtype.val_injective (norm_restrict q) hw size ht
  refine ⟨a₀,bound,h,fun N hN => ?_⟩
  obtain ⟨S,P,_,_,A⟩ := all N hN ∅
  exact ⟨S,P,A⟩

#print axioms anchored_uniform_interval
end GlobalProof.FF
end

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open LiftingAudit LiftingCharZero.PadicFixedDeterminant NewProof.Tower
open scoped Padic MatrixGroups

variable {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
    {M : Frame K}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ext" => IntermediateField k (AlgebraicClosure k)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}


theorem proposition_9_4_interval
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (c : Cross K p) {tr : Transitive K} (C : FrobeniusClasses K)
    (ar : DualityInput M tr p)
    (hq : p = 2 → ∀ S : Finset (FinPrime K), QuadraticApproximation S)
    (hn : 2 ≤ n) (ha : IsLocallyConstant ρ) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (δ : Γ →* O[L,E]ˣ),
      letI := V.dvr
      n^2 < Nat.card L ∧ 3 ≤ r+1 ∧ Uniform p M V.π (V.residual (algebraMap k L) ρ) δ := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨L,hL,E,fe,ce,ae,me,r,h,z,V,B,modR,big,win,a⟩ :=
    prepared F₀ c tr (sourceLaw c (M.chebotarev C) ar) hq
      ha (⟨0,by omega⟩ : Fin n)
  let R := O[L,E]
  let : IsDiscreteValuationRing R := V.dvr
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  rw [Fintype.card_fin] at big
  obtain ⟨alg,_,_,_⟩ := ball_scalars (p:=p) (L:=L) (E:=E)
  obtain ⟨δ,H⟩ := anchored_uniform_interval c C ar hn win V.ir V.adic a
  exact ⟨L,hL,E,fe,ce,ae,me,r,z,V,δ,big,B.exponent,H⟩

#print axioms proposition_9_4_interval
end GlobalProof.FF
end

noncomputable section
namespace GlobalProof.FF
open NewProof Matrix IsLocalRing NewProof.Local NewProof.Tower LiftingAudit LiftingCharZero.PadicFixedDeterminant
open scoped Classical
set_option maxRecDepth 9500
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic MatrixGroups
open NewProof.Framed
set_option maxRecDepth 11500

variable {p n : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Finite k] [CharP k p]
    {M : Frame K}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ext" => IntermediateField k (AlgebraicClosure k)
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
variable {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}



theorem proposition_9_4_exact_interval [TopologicalSpace k] [DiscreteTopology k]
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (hne : ringChar K ≠ p) (ch : Rosen913A K) (ar : Scalar.Arithmetic M p)
    (hn : 2 ≤ n) (hc : Continuous ρ) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (δ : Γ →* O[L,E]ˣ),
      letI := V.dvr
      letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
      n^2 < Nat.card L ∧ 3 ≤ r+1 ∧ IsPrimitiveRoot V.ζ (p^(r+1)) ∧
      V.π.val = (V.ζ - 1 : E) ∧
      O[L,E] = (Algebra.adjoin (WittVector p L) ({V.ζ} : Set E)).toSubring ∧
      Continuous δ ∧ Finite δ.range ∧
      (∀ g, Units.map (residue O[L,E]).toMonoidHom (δ g) =
        GeneralLinearGroup.det (V.residual (algebraMap k L) ρ g)) ∧
      FiniteApproximations p M V.π (V.residual (algebraMap k L) ρ) δ := by
  have c : Cross K p := ⟨function_char F₀,hne⟩
  have ha := (IsLocallyConstant.of_discrete (id : GL (Fin n) k → GL (Fin n) k)).comp_continuous hc
  obtain ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,big,hr,H⟩ :=
    proposition_9_4_interval F₀ c (frobeniusClasses F₀ ch) (ar.duality F₀ c (transitive K)) (c.all_signs F₀) hn (ρ:=ρ) ha
  let : IsDiscreteValuationRing O[L,E] := V.dvr
  let : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E
  refine ⟨L,fl,E,fe,ce,ae,me,r,z,V,δ,big,hr,V.level.1,V.root_eq,?_,
    H.continuous.continuous,H.finite,H.det,uniform_iff.mp H⟩
  rw [← adjoin_root]
  rw [← V.level.2]
  let e := wittFiniteExtension_integerEquiv433 p L E
  ext x
  exact ⟨fun h => (e.symm ⟨x,h⟩).property,fun h => (e ⟨x,h⟩).property⟩


#print axioms proposition_9_4_exact_interval
end GlobalProof.FF
end
