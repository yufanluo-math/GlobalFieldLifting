module

public import FormalJacobianRankAtResidue433
public import ChooseFormalJacobianMinor433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IntermediateField IsLocalRing MvPowerSeries RingTheory.Sequence

/-- The original prime regular special-fibre presentation has a nonzero
selected formal Jacobian minor over its original coefficient field. -/
theorem exists_special_fibre_formal_jacobian_minor_direct433
    {k σ : Type} [Field k] [Finite k] [Fintype σ] {r : ℕ}
    (F : Fin r → MvPowerSeries σ k) [(Ideal.span (Set.range F)).IsPrime]
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn F)) :
    ∃ columns : Fin r ↪ σ,
      LiftingCharZero.FormalArc.selectedJacobianMinor columns F ∉ Ideal.span (Set.range F) := by
  classical
  let p := ringChar k
  have hp : p.Prime := CharP.prime_ringChar k
  let : CharP k p := ⟨ringChar.spec k⟩
  let : ExpChar k p := ExpChar.prime hp
  let P : Ideal (MvPowerSeries σ k) := Ideal.span (Set.range F)
  let A := MvPowerSeries σ k ⧸ P
  let K := P.ResidueField
  let L := FractionRing A
  let e : K ≃ₐ[A] L := (FractionRing.algEquiv A K).symm
  let M : Matrix (Fin r) σ K :=
    Matrix.of fun j i => algebraMap A K (Ideal.Quotient.mk P (pderiv (R := k) i (F j)))
  have hRank : M.rank = r := formalJacobian_fullRank_atResidue433 hp F P rfl hreg
  have hrows : LinearIndependent K M.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, hRank, Fintype.card_fin]
  let f : (σ → K) →+ (σ → L) :=
    { toFun := fun x i => e (x i)
      map_zero' := funext fun _ => map_zero e
      map_add' := fun x y => funext fun i => map_add e (x i) (y i) }
  have hf : Function.Injective f := fun x y h => funext fun i => e.injective (congrFun h i)
  have hmapped := hrows.map_of_surjective_injectiveₛ e f e.surjective hf (fun c x => by
    funext i
    change e (c * x i) = e c * e (x i)
    exact map_mul e c (x i))
  have hRowFormula : (f ∘ M.row) = fun j i =>
      algebraMap A L (Ideal.Quotient.mk P (pderiv (R := k) i (F j))) := by
    funext j i
    change e (algebraMap A K (Ideal.Quotient.mk P (pderiv (R := k) i (F j)))) = _
    exact e.commutes _
  rw [hRowFormula] at hmapped
  exact LiftingCharZero.FormalArc.exists_selectedJacobianMinor_not_mem_of_generic_row_rank F P hmapped

#print axioms exists_special_fibre_formal_jacobian_minor_direct433

end LiftingCharZero.PadicFixedDeterminant
