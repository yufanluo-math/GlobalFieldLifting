module

public import NewProof.FramedActual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Vanishing of all defining equations at every lift

The argument applies without imposing any smoothness condition on the
lift and for any adic complete Noetherian local target of finite residue.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

variable {W B k O G n : Type} [CommRing W] [UniformSpace W]
    [CommRing B] [Algebra W B] [TopologicalSpace B] [Field k]
    [CommRing O] [IsLocalRing O] [UniformSpace O] [IsTopologicalRing O]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsHausdorff (maximalIdeal O) O]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] {T : Finset G}
    {β : G →* GL n k} {ψ : G →* Wˣ} {ρ : G →* GL n O}
    {rW : W →+* k} {rB : B →+* k} {U : G →* GL n B} {inc : W →+* O}
    {j : k →+* ResidueField O}
    [IsTopologicalRing W] [IsUniformAddGroup W] [IsUniformAddGroup O]
    [IsLinearTopology O O] [CompleteSpace O] [T2Space O]
    {ev : MvPowerSeries (Coord T n) W →ₐ[W] B} {c : Coord T n → W} {a : Coord T n → O}

theorem actual_zero (rep : Represents.{0} β ψ rW rB U) (cev : Continuous ev)
    (entry : ∀ v, matEntry U v = ev (affineEntry c v))
    (hi : IsAdic (maximalIdeal O)) (hinc : Continuous inc)
    (hs : (residue O).comp inc = j.comp rW)
    (hρ : Lifts β j ((Units.map inc.toMonoidHom).comp ψ) ρ)
    (ha : HasEval a) (hm : ∀ v, matEntry ρ v = a v + inc (c v))
    {f : MvPowerSeries (Coord T n) W} (hf : ev f = 0) :
    eval₂ inc a f = 0 := by
  apply (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)).mpr
  intro d
  let M := maximalIdeal O
  let A := O ⧸ M^(d+1)
  let q := Ideal.Quotient.mk (M^(d+1))
  let rA : A →+* ResidueField O := Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero d))
  let : Nontrivial A := rA.domain_nontrivial
  let : IsLocalRing A := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : Finite A := finite_quotient_iff.mpr ⟨_,le_rfl⟩
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  have cq : Continuous q :=
    continuous_adic_to_Artin_of_ideal_map433 q hi
      (map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective).le
  have sr : Function.Surjective rA := fun x => by
    obtain ⟨z,rfl⟩ := residue_surjective x
    exact ⟨q z,rfl⟩
  have he : q (eval₂ inc a f) = q 0 :=
    (actual_mod rep cev entry hinc hs hρ ha hm q cq rA rfl sr hf).trans (map_zero q).symm
  apply SModEq.sub_mem.mpr
  rw [smul_eq_mul,Ideal.mul_top]
  exact Ideal.pow_le_pow_right (Nat.le_succ d) (Ideal.Quotient.eq.mp he)

#print axioms actual_zero
end NewProof.Framed
