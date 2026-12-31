module

public import NewProof.FramedSplitting
public import NewProof.FramedLiteral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Equations for the actual universal representation in the enlarged order
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing RingTheory.Sequence LiftingCharZero.PadicFixedDeterminant
open scoped Padic MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {F k n B : Type} [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Module.Finite ℚ_[p] F] [Field k] [Finite k] [CharP k p]
    [Fintype n] [DecidableEq n] [Nonempty n]
    [TopologicalSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [CommRing B] [IsLocalRing B] [TopologicalSpace B] [Algebra (WittVector p k) B]

local notation "W" => WittVector p k
local notation "rW" => (WittVector.constantCoeff : W →+* k)

variable {T : Finset (LocalGalois F)} {β : LocalGalois F →* GL n k}

omit [Finite k] [CharP k p] [IsTopologicalRing (WittVector p k)] in
theorem enlarged_equations (mats : Matsumura212) (bip : BIP)
    (cβ : IsLocallyConstant β)
    (M : EntryPresentation (B := B) rW (teichDet p β) β T)
    (e : Enlargement p F β) :
    let σ := Coord T n
    let J := RingHom.ker M.evaluate
    let U := MvPowerSeries.map (σ := σ) (algebraMap W e.S)
    let h := MvPowerSeries.map (σ := σ) (residue e.S)
    ∃ (b : ℕ) (P : Fin b → MvPowerSeries σ e.S),
      J.map U = Ideal.span (Set.range P) ∧
      (Ideal.span (Set.range fun j => h (P j))).IsPrime ∧
      IsRegular (MvPowerSeries σ (ResidueField e.S)) (List.ofFn fun j => h (P j)) ∧
      Fintype.card σ = (Fintype.card n ^ 2 - 1) * (Module.finrank ℚ_[p] F + 1) + b := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible e.S
  have hk : RingHom.ker (residue e.S) = Ideal.span {t} := by
    rw [ker_residue,ht.maximalIdeal_eq]
  have hg := bip_geometry bip e.field e.res residue_surjective hk ht e.continuous e.split
    cβ (teichDet_locally_constant p cβ) (teichDet_reduction p β) M.core M.quotient
  let J := (RingHom.ker M.evaluate).map (MvPowerSeries.map (algebraMap W e.S))
  let f := Ideal.Quotient.mkₐ e.S J
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  obtain ⟨b,P,hP,hprime,hreg,hd⟩ := integral_presentation mats residue_surjective hk
    (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) hf hg
  have hker : RingHom.ker f = J := Ideal.mk_ker
  exact ⟨b,P,hker.symm.trans hP,hprime,hreg,hd⟩

#print axioms enlarged_equations
end NewProof.Framed
