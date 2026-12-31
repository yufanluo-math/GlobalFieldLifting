module

public import NewProof.FramedGeometry

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Lifting the reduced regular equations

For a fixed presentation choose integral preimages of the equations
inside its kernel. Flatness makes the uniformizer regular on the target,
so Nakayama gives generation of the whole kernel.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing RingTheory.Sequence LiftingCharZero.PadicFixedDeterminant

variable {S L B σ : Type} [CommRing S] [Field L] [CommRing B] [Algebra S B]
    [IsLocalRing S] [IsNoetherianRing S] [Fintype σ]
    {t : S} {r : S →+* L}

theorem lift_equations [Module.Flat S B] {b : ℕ}
    (hs : Function.Surjective r) (ht : RingHom.ker r = Ideal.span {t})
    (ht' : t ∈ nonZeroDivisors S)
    {f : MvPowerSeries σ S →ₐ[S] B} (u : Fin b → MvPowerSeries σ L)
    (hu : (RingHom.ker f).map (MvPowerSeries.map r) = Ideal.span (Set.range u)) :
    ∃ F : Fin b → MvPowerSeries σ S, RingHom.ker f = Ideal.span (Set.range F) ∧
      (fun j => MvPowerSeries.map r (F j)) = u := by
  let h := MvPowerSeries.map (σ := σ) r
  have hh : Function.Surjective h := powerSeries_map_surjective r hs
  have aux (j : Fin b) : ∃ x ∈ RingHom.ker f, h x = u j := by
    apply (Ideal.mem_map_iff_of_surjective h hh).mp
    exact hu.symm ▸ Ideal.subset_span ⟨j,rfl⟩
  choose F hF he using aux
  have eq : (fun j => h (F j)) = u := funext he
  have htm : t ∈ maximalIdeal S := by
    rw [← ker_eq_maximalIdeal r hs,ht]
    exact Ideal.mem_span_singleton_self _
  have hct : (C t : MvPowerSeries σ S) ∈ maximalIdeal (MvPowerSeries σ S) := by
    rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,constantCoeff_C]
    exact (mem_maximalIdeal _).mp htm
  have reg : Function.Injective (fun b : B => f (C t) * b) := by
    have a := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ht'
    simpa only [show f (C t) = _ from f.commutes t, IsSMulRegular, Algebra.smul_def] using a
  refine ⟨F,?_,eq⟩
  apply ker_eq_span_of_special_fibre_generators f.toRingHom h hh (C t) hct
    (ker_map_powerSeries_of_principal_ker r t ht) reg F hF
  rw [eq]
  exact hu

theorem integral_presentation (mats : Matsumura212) [Finite L] {d : ℕ}
    (hs : Function.Surjective r) (ht : RingHom.ker r = Ideal.span {t})
    (ht' : t ∈ nonZeroDivisors S)
    {f : MvPowerSeries σ S →ₐ[S] B} (hf : Function.Surjective f)
    (geom : FibreGeometry L B t d) :
    ∃ (b : ℕ) (F : Fin b → MvPowerSeries σ S),
      RingHom.ker f = Ideal.span (Set.range F) ∧
      (Ideal.span (Set.range fun j => MvPowerSeries.map r (F j))).IsPrime ∧
      IsRegular (MvPowerSeries σ L) (List.ofFn fun j => MvPowerSeries.map r (F j)) ∧
      Fintype.card σ = d + b := by
  obtain ⟨b,u,hu,hp,hreg,hd⟩ := regular_presentation mats hs ht hf geom
  let : Module.Flat S B := geom.1
  obtain ⟨F,hF,he⟩ := lift_equations hs ht ht' u hu
  exact ⟨b,F,hF,he.symm ▸ hp,he.symm ▸ hreg,hd⟩

#print axioms integral_presentation
end NewProof.Framed
