module

public import FormalFrobeniusCoordinateSubfamily433
public import FrobeniusDerivationConstants433
public import FormalJacobianKernelDerivation433
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing MvPowerSeries RingTheory.Sequence

/-- The actual formal Jacobian at the prime of a regular presentation has
full row rank over the residue field of the prime localization. -/
theorem formalJacobian_fullRank_atResidue433 {k σ : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] {p : ℕ} [CharP k p] [ExpChar k p] [PerfectRing k p]
    (hp : p.Prime) {r : ℕ} (F : Fin r → MvPowerSeries σ k)
    (P : Ideal (MvPowerSeries σ k)) [P.IsPrime] (hP : P = Ideal.span (Set.range F))
    (hregular : IsRegular (MvPowerSeries σ k) (List.ofFn F)) :
    (Matrix.of (fun j i => algebraMap (MvPowerSeries σ k ⧸ P) P.ResidueField
      (Ideal.Quotient.mk P (pderiv (R := k) i (F j)))) : Matrix (Fin r) σ P.ResidueField).rank = r := by
  let S := MvPowerSeries σ k
  let A := S ⧸ P
  let K := P.ResidueField
  let : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  have hmap (c : k) : algebraMap k K c =
      algebraMap A K (Ideal.Quotient.mk P (algebraMap k S c)) := rfl
  let : IsScalarTower k A K := ⟨fun c a z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf : c • Ideal.Quotient.mk P f = Ideal.Quotient.mk P (c • f) :=
      (Submodule.Quotient.mk_smul (P : Submodule S S) c f).symm
    rw [hf]
    simp only [Algebra.smul_def, hmap, map_mul, mul_assoc]⟩
  let : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  let : ExpChar K p := formalLocalizationResidueExpChar433 P
  let M : Matrix (Fin r) σ K := Matrix.of fun j i =>
    algebraMap A K (Ideal.Quotient.mk P (pderiv (R := k) i (F j)))
  let a (i : σ) : K := algebraMap A K (Ideal.Quotient.mk P (X i))
  have hlist : Ideal.ofList (List.ofFn F) = P := by
    rw [hP]
    exact congrArg Ideal.span (Set.ext fun g => List.mem_ofFn' F g)
  obtain ⟨t, ht, hgen⟩ :=
    exists_formalFrobeniusCoordinateSubfamily433 hp P (List.ofFn F) hregular hlist
  have hcount : r ≤ Fintype.card σ := by
    simpa only [List.length_ofFn] using
      (formalPrimeFrobeniusDegree433 hp P (List.ofFn F) hregular hlist).2.2
  let W := LinearMap.ker M.mulVecLin
  let readCoordinates : W →ₗ[K] (↥t → K) :=
    { toFun := fun v i => v.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective readCoordinates := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hv0 : M.mulVecLin v.val = 0 := v.property
    have hvRow (j : Fin r) : (∑ i, algebraMap A K
        (Ideal.Quotient.mk P (pderiv (R := k) i (F j))) * v.val i) = 0 := congrFun hv0 j
    let D := formalJacobianKernelDerivation433 P F hP v.val hvRow
    have hzero (x : K) (hx : x ∈ a '' (t : Set σ)) : D.1 x = 0 := by
      obtain ⟨i, hi, rfl⟩ := hx
      have hval := congrFun hv (⟨i, hi⟩ : ↥t)
      exact (D.2 i).trans hval
    have hz : D.1 = 0 :=
      derivation_eq_zero_of_adjoin_frobenius_image_eq_top433 D.1 _ hgen hzero
    apply Subtype.ext
    funext i
    rw [← D.2 i, hz]
    rfl
  have hdim : Module.finrank K W ≤ Fintype.card σ - r := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ht, List.length_ofFn] using h
  have hnull : M.rank + Module.finrank K W = Fintype.card σ := by
    simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hupper : M.rank ≤ r := Matrix.rank_le_card_height M |>.trans (Fintype.card_fin r).le
  change M.rank = r
  omega

#print axioms formalJacobian_fullRank_atResidue433

end LiftingCharZero.PadicFixedDeterminant
