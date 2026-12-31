module

public import GlobalProof.Start
public import NewProof.TowerPair

@[expose] public section


/-!
# Choosing the residue extension and two compatible cyclotomic levels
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
variable {p s d h : ℕ} [Fact p.Prime] {ι k : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field k] [Finite k] [CharP k p]
    {ρ : Gal(AlgebraicClosure K/K) →* GL ι k}
local notation "Ext" => IntermediateField k (AlgebraicClosure k)

open LiftingAudit LiftingCharZero.PadicFixedDeterminant NewProof.Graded NewProof.Bootstrap
variable {M : Frame K} {r : ℕ}
local notation "O[" L "," E "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)


theorem prepared (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) (tr : Transitive K) (ar : SourceLaw M p)
    (hq : p = 2 → ∀ S : Finset (FinPrime K), QuadraticApproximation S)
    (ha : IsLocallyConstant ρ) (i₀ : ι) :
    ∃ (L : Ext) (_ : Finite L) (E : Type) (_ : Field E) (_ : CharZero E)
      (_ : Algebra (wittBaseField p L) E) (_ : Module.Finite (wittBaseField p L) E)
      (r h : ℕ) (z : AlgebraicClosure (wittBaseField p L)) (V : Layer p r L z E)
      (B : Parameters O[L,E] V.π p (r+1) h)
      (_ : Module (ZMod p) (O[L,E] ⧸ maximalIdeal O[L,E])),
      letI := V.dvr
      Fintype.card ι ^ 2 < Nat.card L ∧ Window p i₀ V.π h ∧
        Anchored M B (V.residual (algebraMap k L) ρ) := by
  obtain ⟨S,hs₀,hu⟩ := M.initial_set F (ρ:=ρ) ha
  obtain ⟨L,hL,big,suit⟩ := M.choose_suitable_field c (ρ:=ρ) ha S
  obtain ⟨s,_,hs,hn⟩ := choose_depth p 0 (Fintype.card ι)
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
  let f := (wittFiniteExtension_integerMap433 p L E).comp (NewProof.Framed.zToWitt p L)
  have ha' := start F c tr ar suit ha hs₀ hu (fun h => hq h S) e V.adic U.adic U.teich
    U.teich_red (U.dyadic (by omega) hn) f i₀ U.sec.toRingHom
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


#print axioms prepared
end GlobalProof.FF
end
