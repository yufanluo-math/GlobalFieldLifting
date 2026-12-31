module

public import GlobalProof.IntervalLift
public import GlobalProof.Exact

@[expose] public section


/-!
# Proposition 10.1 over function fields with unrestricted residue cardinality
-/

-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace GlobalProof
open NewProof NewProof.Selmer.Triples
open Matrix IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 8500

variable (F : Type) [Field F] [Finite F] {K R E D n : Type} [Field K]
  [Algebra (RatFunc F) K] [FunctionField F K] [CommRing R]
  [IsDomain R] [IsDiscreteValuationRing R] [Group D] [TopologicalSpace D] [DiscreteTopology D]
  {p : ℕ} [Fact p.Prime] {π : R}

include F

local notation "Γ" => Gal(AlgebraicClosure K/K)

variable [CharZero R] [CharP (ResidueField R) p]

variable [Algebra ℤ_[p] R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] [CompactSpace R] [Finite D] [Algebra.IsAlgebraic ℤ_[p] R]
  [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

theorem function_field_precision_interval (hne : ringChar K ≠ p) {m : ℕ} (δ : D →* Rˣ) (hm : 2 ≤ m)

    (hπ : Irreducible π) (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    (P : Γ →* GL (Fin m) (ResidueField R)) (d : Γ →* D)
    (hP : IsLocallyConstant (P : Γ → GL (Fin m) (ResidueField R))) (hd : Continuous d) :
    Nonempty (IntervalPrecision δ (P.prod (d.prod (Cyclotomic.epsilon p K))).range π
      (⟨0,by omega⟩ : Fin m) ⟨1,by omega⟩) := by
  let : CompactSpace Γ := ag_compact K
  obtain ⟨e,pos,ram⟩ := ramification_index (p := p) hπ
  exact choose_interval_precision δ hm hπ adic hinj hp hE pos ram P d (Cyclotomic.epsilon p K) hP hd
    (cyclotomicCharacter.continuous p K (AlgebraicClosure K)) (ff_eventual_norm F p hne P d hP hd)


#print axioms function_field_precision_interval
end GlobalProof
end

noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Selmer Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 11500

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {R n Δ : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℤ_[p] R]
  [Group Δ] [TopologicalSpace R] [TopologicalSpace Δ]
  {δ : Δ →* Rˣ} {π : R} {i j : n}
  [IsTopologicalRing R] [DiscreteTopology Δ] [Finite (ResidueField R)]
  [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R] [Finite Δ]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "𝔪" => maximalIdeal R

theorem global_lift_interval (M : Frame K) (c : Cross K p) (T : Transitive K)
    (C : FrobeniusClasses K) (ar : ∃ inv, FFTheorems (places K) ε R inv)
    (S₀ : Finset (FinPrime K)) (hne : S₀.Nonempty) (a₀ : ℕ)
    (ρ : Γ →* GL n (ResidueField R)) (d : Γ →* Δ)
    (A : Triples.IntervalSetup δ (ρ.prod (d.prod ε)).range π i j)
    (P : Γ →* GL n (Graded.trunc 𝔪 A.N))
    (depth : A.tameDepth ≤ a₀) (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (δinj : Function.Injective δ) (lc : IsLocallyConstant P) (hd : Continuous d)
    (res : ∀ g, GeneralLinearGroup.map (Graded.res 𝔪 A.positive) (P g) = ρ g)
    (det : ∀ g, GeneralLinearGroup.det (P g) =
      Units.map (Graded.proj 𝔪 A.N).toMonoidHom (δ (d g)))
    (full : (Graded.joint ρ (δ.comp d) ε).map P = Graded.gamma (Graded.layerIdeal 𝔪 A.N) 1)
    (sp : M.sites.Supported S₀ P) (sd : M.sites.Supported S₀ d)
    (charts : ∀ v ∈ S₀, ∃ b, M.sites.prime b = v ∧
      ∃ U : M.sites.decomp b →* GL n R,
        Mixed.LocalLift (M.sites.decomp b) P (δ.comp d) U ∧ ∃ a ≤ a₀,
        Nonempty (Local.Family π (2*A.W-1) a (Fintype.card n ^ 2 - 1) U)) :
    ∃ S : Finset (FinPrime K), S₀ ⊆ S ∧ ∃ U : Γ →* GL n R,
      Continuous U ∧ M.sites.Supported S U ∧
      (∀ g, GeneralLinearGroup.det (U g) = δ (d g)) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U g) = ρ g) := by
  classical
  let : CompactSpace Γ := ag_compact K
  obtain ⟨F,hr,hfd,hfu,V⟩ := Triples.IntervalSetup.seed_bridge A M.sites (places K) S₀ kind a₀ ρ d ε
    rfl δinj P lc hd (cyclotomicCharacter.continuous p K (AlgebraicClosure K))
    res det full sp sd (M.cyclotomic_supported c S₀) (M.outside S₀) (M.maps T) charts
  have hB : Nonempty ((places K).Arithmetic S₀ F.data.seed.u) := by
    rw [hfu]
    exact ⟨M.arithmetic c T C S₀⟩
  have hL : Nonempty (Standard.Laws (places K) S₀ F.data.seed.u π) := by
    rw [hfu]
    exact M.ffLaws (fun v => cyclo_inertia c (base v)) ar hne π
  obtain ⟨B⟩ := hB
  obtain ⟨L⟩ := hL
  obtain ⟨W,⟨t⟩⟩ := Triples.IntervalSetup.FixedSeed.from_laws (F := F) (a₀ := a₀) B ⟨rfl,fun _ _ => rfl⟩ L
  obtain ⟨S,sub,_,U,cont,un,det',res'⟩ := Triples.IntervalSetup.FixedSeed.from_initial W t depth prec
    (fun v h => Classical.choice (V v h))
  rw [hfd] at det'
  rw [hr] at res'
  exact ⟨S,sub,U,cont,M.supported T un,det',res'⟩

#print axioms global_lift_interval
#check global_lift_interval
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
open NewProof.Number (Norm norm_extend)
set_option maxRecDepth 11500

variable {p n e s w h r N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R]
    {M : Frame K} {π : R} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ} {Q : ℤ_[p]ˣ} {S : Finset (FinPrime K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(AlgebraicClosure K/K)

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalRing R] [T2Space R] [CharZero R]
    [Algebra ℤ_[p] R]

omit [CharZero R] [T2Space R] in
theorem stop_uniform_interval (c : Cross K p) (tr : Transitive K) (cheb : FrobeniusClasses K)
    (laws : ∃ inv, FFTheorems (GlobalProof.FF.places K) (cyclotomic K Ω p) R inv)
    (hp : Irreducible π) (U : Uniform p M π ρ χ)
    [TopologicalSpace χ.range] [DiscreteTopology χ.range]
    (cc : Continuous χ.rangeRestrict)
    {i j : Fin n}
    (C : Selmer.Triples.IntervalPrecision χ.range.subtype
      (ρ.prod (χ.rangeRestrict.prod (cyclotomic K Ω p))).range π i j) :
    FixedLift M ρ χ := by
  let : Finite χ.range := U.finite
  have q : Norm ρ χ.rangeRestrict C.Q₀ C.s C.e :=
    ⟨C.positive,C.ram,(le_max_left _ _).trans C.size,C.base,C.target.norm⟩
  obtain ⟨a₀,_,N₀,all⟩ := U.approximations C.width C.width_pos C.s C.e C.Q₀ C.multiple
    (norm_extend q) ((le_max_right _ _).trans C.size)
  -- Increase the depth before choosing the one finite approximation.
  let a₁ := max a₀ (NewProof.AuxTame.depth (C.s +
    GlobalProof.FF.TameBounds.maxGap R (Fintype.card (Fin n))) (2*C.W-1))
  obtain ⟨N,hN,h',prec,_⟩ := C.choose_height a₁ N₀
  obtain ⟨S,P,H⟩ := all N hN
  let : IsAdicComplete (principalAdicIdeal π) R :=
    (show 𝔪 = principalAdicIdeal π from hp.maximalIdeal_eq) ▸ ‹IsAdicComplete 𝔪 R›
  obtain ⟨S',sub,A,ca,un,det,red⟩ :=
    global_lift_interval M c tr cheb laws S H.req a₁ ρ χ.rangeRestrict (C.atHeight N h') P
      (le_max_right _ _) prec Subtype.val_injective H.lc cc H.red H.det
      H.full H.sp H.sd (by
        intro v hv
        obtain ⟨b,eb,U,hu,a,ha,h⟩ := H.charts v hv
        exact ⟨b,eb,U,hu,a,ha.trans (le_max_left _ _),h⟩)
  exact ⟨S',A,H.req.mono sub,ca,un,det,red⟩

variable [CompactSpace R] [Module.Finite ℤ_[p] R]
theorem proposition_10_1_interval (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (c : Cross K p) (tr : Transitive K) (cheb : FrobeniusClasses K)
    (laws : ∃ inv, FFTheorems (GlobalProof.FF.places K) (cyclotomic K Ω p) R inv)
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hn : 2 ≤ n)
    {A : Gal(AlgebraicClosure K/K) →* GL (Fin n) κ} {δ : Gal(AlgebraicClosure K/K) →* Rˣ}
    (hA : Uniform p M π A δ) : FixedLift M A δ := by
  let : Finite δ.range := hA.finite
  let : TopologicalSpace δ.range := ⊥
  let : DiscreteTopology δ.range := ⟨rfl⟩
  have hd : Continuous δ.rangeRestrict := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [hA.continuous.eventually_eq g] with x hx
    exact Subtype.ext hx
  have adic : IsAdic (Ideal.span {π}) := hp.maximalIdeal_eq ▸ hi
  obtain ⟨C⟩ := GlobalProof.function_field_precision_interval F₀ c.ne δ.range.subtype hn hp adic hinj
    (Tower.scalar_continuous hinj hi) hE A δ.rangeRestrict hA.residual hd
  exact stop_uniform_interval c tr cheb laws hp hA hd C

#print axioms proposition_10_1_interval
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



theorem proposition_10_1_interval_exact
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (hne : ringChar K ≠ p) (ch : Rosen913A K) (ar : Scalar.Arithmetic M p)
    {L E : Type} [Field L] [Finite L] [CharP L p]
    [Field E] [CharZero E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    {r : ℕ} {z : AlgebraicClosure (wittBaseField p L)} (V : Layer p r L z E)
    (hn : 2 ≤ n) :
    letI := V.dvr
    ∀ {A : Γ →* GL (Fin n) (ResidueField O[L,E])} {δ : Γ →* O[L,E]ˣ},
      FiniteApproximations p M V.π A δ → OnQuotient M A δ := by
  intro A δ U
  have c : Cross K p := ⟨function_char F₀,hne⟩
  let F := WittFiniteSpectralCarrier433 p L E
  let R := O[L,E]
  let : IsDiscreteValuationRing R := V.dvr
  have H := uniform_iff.mpr U
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  let : CompactSpace R := (NewProof.Framed.compact_proper F V.adic).1
  obtain ⟨alg,fin,inj,_⟩ := ball_scalars (p:=p) (L:=L) (E:=E)
  let : IsFractionRing R F := ball_fraction (p:=p) (L:=L) (E:=E)
  have fixed := proposition_10_1_interval F F₀ c (transitive K) (frobeniusClasses F₀ ch) (ar.selmerInput R inj) inj
    (show Continuous (algebraMap R F) from continuous_subtype_val) V.ir V.adic hn H
  exact fixed_lift_iff.mp fixed

#print axioms proposition_10_1_interval_exact
end GlobalProof.FF
end
