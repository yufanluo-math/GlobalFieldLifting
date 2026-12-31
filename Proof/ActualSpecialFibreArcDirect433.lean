module

public import DirectSpecialFibreJacobian433
public import TransverseFormalArc433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries RingTheory.Sequence LiftingCharZero.FormalArc

/-- An actual transverse arc of the regular prime special fibre, using
the direct rank calculation for the original formal Jacobian. -/
theorem exists_transverse_arc_of_presented_special_fibre_direct433
    {p : ℕ} [Fact p.Prime] {k σ R : Type} [Field k] [Finite k] [CharP k p]
    [Fintype σ] [CommRing R] {r : ℕ}
    {B : Type*} [CommRing B] [IsDomain B]
    (red : R →+* k) (q : MvPowerSeries σ k →+* B) (F : Fin r → MvPowerSeries σ R)
    (hker : RingHom.ker q = Ideal.span (Set.range fun j => MvPowerSeries.map red (F j)))
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn fun j => MvPowerSeries.map red (F j))) :
    ∃ (columns : Fin r ↪ σ) (l : Type) (_ : Field l) (_ : Finite l)
      (ι : k →+* l) (x : σ → PowerSeries l),
      (∀ i, PowerSeries.constantCoeff (x i) = 0) ∧
      (∀ j, evalAlongArc ι x (MvPowerSeries.map red (F j)) = 0) ∧
      evalAlongArc ι x (MvPowerSeries.map red (selectedJacobianMinor columns F)) ≠ 0 := by
  let G (j : Fin r) := MvPowerSeries.map red (F j)
  let P : Ideal (MvPowerSeries σ k) := Ideal.span (Set.range G)
  have hkerP : RingHom.ker q = P := hker
  let : P.IsPrime := hkerP ▸ RingHom.ker_isPrime q
  obtain ⟨columns, hminor⟩ := exists_special_fibre_formal_jacobian_minor_direct433 G hreg
  have hnonzero : MvPowerSeries.map red (selectedJacobianMinor columns F) ∉ P := by
    rw [map_selectedJacobianMinor]
    exact hminor
  obtain ⟨l, hfield, hfinite, ι, x, hx, heq, hΔ⟩ := exists_transverse_formal_arc
    G (MvPowerSeries.map red (selectedJacobianMinor columns F)) P rfl hnonzero
  exact ⟨columns, l, hfield, hfinite, ι, x, hx, heq, hΔ⟩

#print axioms exists_transverse_arc_of_presented_special_fibre_direct433

end LiftingCharZero.PadicFixedDeterminant
