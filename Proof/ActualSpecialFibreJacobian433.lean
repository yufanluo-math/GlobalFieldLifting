module

public import SpecialFibreGenericJacobian433
public import TransverseFormalArc433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries RingTheory.Sequence

/-- Use the actual specialization map to the integral-domain special fibre.
The ring map sends one of the original formal Jacobian minors to a nonzero
element of that actual fibre. -/
theorem exists_nonzero_formal_minor_in_presented_special_fibre433
    {k σ : Type} [Field k] [Finite k] [Fintype σ] {r : ℕ}
    {B : Type*} [CommRing B] [IsDomain B]
    (q : MvPowerSeries σ k →+* B) (F : Fin r → MvPowerSeries σ k)
    (hker : RingHom.ker q = Ideal.span (Set.range F))
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn F))
    (hw : FormalGenericJacobianCriterion433 k) :
    ∃ columns : Fin r ↪ σ,
      q (LiftingCharZero.FormalArc.selectedJacobianMinor columns F) ≠ 0 := by
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  let : (Ideal.span (Set.range F)).IsPrime := hker ▸ hprime
  obtain ⟨columns, hminor⟩ := exists_special_fibre_formal_jacobian_minor433 F hreg hw
  refine ⟨columns, fun hz => hminor ?_⟩
  rw [← hker, RingHom.mem_ker]
  exact hz

#print axioms exists_nonzero_formal_minor_in_presented_special_fibre433

/-- The prime regular-special-fibre presentation and the formal Jacobian
criterion supply an actual transverse arc for the chosen integral equations.
Its minor is the reduction of the original integral formal minor. -/
theorem exists_transverse_arc_of_presented_special_fibre433
    {p : ℕ} [Fact p.Prime] {k σ R : Type} [Field k] [Finite k] [CharP k p]
    [Fintype σ] [CommRing R] {r : ℕ}
    {B : Type*} [CommRing B] [IsDomain B]
    (red : R →+* k) (q : MvPowerSeries σ k →+* B) (F : Fin r → MvPowerSeries σ R)
    (hker : RingHom.ker q = Ideal.span (Set.range fun j => MvPowerSeries.map red (F j)))
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn fun j => MvPowerSeries.map red (F j)))
    (hw : FormalGenericJacobianCriterion433 k) :
    ∃ (columns : Fin r ↪ σ) (l : Type) (_ : Field l) (_ : Finite l)
      (ι : k →+* l) (x : σ → PowerSeries l),
      (∀ i, PowerSeries.constantCoeff (x i) = 0) ∧
      (∀ j, LiftingCharZero.FormalArc.evalAlongArc ι x (MvPowerSeries.map red (F j)) = 0) ∧
      LiftingCharZero.FormalArc.evalAlongArc ι x
        (MvPowerSeries.map red (LiftingCharZero.FormalArc.selectedJacobianMinor columns F)) ≠ 0 := by
  let G (j : Fin r) := MvPowerSeries.map red (F j)
  let P : Ideal (MvPowerSeries σ k) := Ideal.span (Set.range G)
  have hkerP : RingHom.ker q = P := hker
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  let : P.IsPrime := hkerP ▸ hprime
  obtain ⟨columns, hminor⟩ := exists_nonzero_formal_minor_in_presented_special_fibre433 q G hker hreg hw
  have hnonzero : MvPowerSeries.map red
      (LiftingCharZero.FormalArc.selectedJacobianMinor columns F) ∉ P := by
    rw [LiftingCharZero.FormalArc.map_selectedJacobianMinor]
    refine fun h => hminor ?_
    exact RingHom.mem_ker.mp (hkerP.symm ▸ h : _ ∈ RingHom.ker q)
  obtain ⟨l, hfield, hfinite, ι, x, hx, heq, hΔ⟩ := LiftingCharZero.FormalArc.exists_transverse_formal_arc
    G (MvPowerSeries.map red (LiftingCharZero.FormalArc.selectedJacobianMinor columns F)) P rfl hnonzero
  exact ⟨columns, l, hfield, hfinite, ι, x, hx, heq, hΔ⟩

#print axioms exists_transverse_arc_of_presented_special_fibre433

end LiftingCharZero.PadicFixedDeterminant
