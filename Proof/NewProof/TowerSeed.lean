module

public import NewProof.TowerStart
public import NewProof.TowerPair

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The seed for the mixed-characteristic argument. The order of
the marked root and the p-power used for the window are independent.
The high residue embedding is the one induced by the same Witt map. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Tower NewProof.Framed NewProof.Local IsLocalRing
open NumberField GroundTheory.ProfCoh NewProof.Selmer.Number
open scoped Padic Classical
set_option maxRecDepth 5800
set_option maxHeartbeats 3800000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p s d h : ℕ} [Fact p.Prime] {ι k : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field k] [Finite k] [CharP k p]
    {S : Finset (FinPlace K)} {ρ : Gal(Ω/K) →* GL ι k}
local notation "Ext" => IntermediateField k (AlgebraicClosure k)

open LiftingAudit LiftingCharZero.PadicFixedDeterminant NewProof.Graded NewProof.Bootstrap
variable {M : Orientation K} {r : ℕ}
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)

def Seed (M : Orientation K) (p : ℕ) [Fact p.Prime] (i₀ : ι) {R : Type} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
    (A : Gal(Ω/K) →* GL ι (ResidueField R)) : Prop :=
  ∃ (_ : Module (ZMod p) (R ⧸ maximalIdeal R)) (π : R) (r h : ℕ) (B : Parameters R π p r h),
    Irreducible π ∧ IsAdic (maximalIdeal R) ∧ Window p i₀ π h ∧ Anchored M B A

def Ready (M : Orientation K) (p : ℕ) [Fact p.Prime] (i₀ : ι) (ρ : Gal(Ω/K) →* GL ι k)
    (L : Ext) [Finite L] [CharP k p] (E : Type) [Field E]
    [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E] : Prop :=
  let R := ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
  ∃ (_ : IsDiscreteValuationRing R) (e : L ≃+* ResidueField R),
    (residue R).comp (wittFiniteExtension_integerMap433 p L E) =
      e.toRingHom.comp WittVector.constantCoeff ∧
    IsAdicComplete (maximalIdeal R) R ∧ Fintype.card ι ^ 2 < Nat.card L ∧
    Seed M p i₀ ((GeneralLinearGroup.map (e.toRingHom.comp (algebraMap k L))).comp ρ)

theorem prepared (spl : FiniteSplitting) (mat : Matsumura212) (bip : BIP)
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (tame : Away K p) (pres : M.Presentations p) (ar : SourceLaw M Ω p)
    (ha : IsLocallyConstant ρ) (i₀ : ι) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r h : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (B : Parameters O[L,E] V.π p (r+1) h)
      (_ : Module (ZMod p) (O[L,E] ⧸ maximalIdeal O[L,E])),
      letI := V.dvr
      Fintype.card ι ^ 2 < Nat.card L ∧ Window p i₀ V.π h ∧
        Anchored M B (V.residual (algebraMap k L) ρ) := by
  obtain ⟨S,hall,hu⟩ := initial_set (p:=p) j ha
  obtain ⟨L,hL,big,suit,s,hs,hn,hv⟩ := common_level spl mat bip j ha tame S
  obtain ⟨h,hh,hw⟩ := Tower.choose_window (p:=p) L i₀
  obtain ⟨D,E,df,dc,da,dm,ef,ec,ea,em,r,z,z',U,V,B,e,he,_⟩ := Tower.pair p s L hh
  let R := O[L,E]
  let T := O[L,D]
  let : IsDiscreteValuationRing R := V.dvr
  let : IsDiscreteValuationRing T := U.dvr
  let : Finite (ResidueField R) := Finite.of_injective V.sec.symm V.sec.symm.injective
  let : Finite (ResidueField T) := Finite.of_injective U.sec.symm U.sec.symm.injective
  let : CharP (ResidueField R) p := charP_of_injective_ringHom (f:=V.sec.toRingHom) V.sec.injective p
  let : CharP (ResidueField T) p := charP_of_injective_ringHom (f:=U.sec.toRingHom) U.sec.injective p
  let : IsAdicComplete (maximalIdeal R) R := V.complete
  let : IsAdicComplete (maximalIdeal T) T := U.complete
  let : ∀ n, Finite (trunc (maximalIdeal R) n) := fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  let : ∀ n, Finite (trunc (maximalIdeal T) n) := fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  let modR : Module (ZMod p) (R ⧸ maximalIdeal R) :=
    (ZMod.castHom (dvd_refl p) (ResidueField R)).toAlgebra.toModule
  let : Module (ZMod p) (R ⧸ maximalIdeal R) := modR
  let f := (wittFiniteExtension_integerMap433 p L E).comp (zToWitt p L)
  have ha' := start pres ar j l suit ha hu hall e V.ir V.adic U.adic U.teich
    U.teich_red (U.dyadic (by omega) hn) f i₀ U.sec.toRingHom
    (fun v h' => hv v h' U V e)
  have hef : e.high (U.residual (algebraMap k L) ρ) = V.residual (algebraMap k L) ρ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    let x := algebraMap k L ((ρ g).val i j)
    change e.ext (U.sec x) = V.sec x
    rw [he]
    exact congrArg V.sec (U.sec.symm_apply_apply x)
  exact ⟨L,hL,E,ef,ec,ea,em,r,h,z',V,B,modR,big,hw R V.π V.ir B.ram V.sec,
    (congrArg (Anchored M B) hef).mp ha'⟩

theorem ready (spl : FiniteSplitting) (mat : Matsumura212) (bip : BIP)
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (tame : Away K p) (pres : M.Presentations p) (ar : SourceLaw M Ω p)
    (ha : IsLocallyConstant ρ) (i₀ : ι) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E),
      Ready M p i₀ ρ L E := by
  obtain ⟨L,hL,E,ef,ec,ea,em,r,h,z,V,B,modR,big,win,seed⟩ :=
    prepared spl mat bip j l tame pres ar ha i₀
  exact ⟨L,hL,E,ef,ec,ea,em,V.dvr,V.sec,V.witt,V.complete,big,
    modR,V.π,r+1,h,B,V.ir,V.adic,win,seed⟩

#print axioms prepared
#print axioms ready
end NewProof.Number
end
