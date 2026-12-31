module

public import NewProof.FramedEntries
public import NewProof.FramedContinuous

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reading the shifted entries of a specialization

The entry identities hold for any specialization agreeing with formal
evaluation. The proof uses only the evaluations of constants and of
the individual variables.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology

variable {G n W B O α : Type} [Group G] [Fintype n] [DecidableEq n]
    [CommRing W] [CommRing B] [CommRing O] [Algebra W B] [UniformSpace W]
    [UniformSpace O] {T : Finset G}

theorem eval_entries {U : G →* GL n B} {c : Coord T n → W}
    {e : MvPowerSeries (Coord T n) W →ₐ[W] B}
    (h : ∀ j, matEntry U j = e (affineEntry c j))
    (inc : W →+* O) (a : α → O) (i : α ≃ Coord T n) (φ : B →+* O)
    (hev : ∀ f, φ (e f) = eval₂ inc (a ∘ i.symm) f) (j : α) :
    matEntry (transportRep φ U) (i j) = a j + inc (c (i j)) := by
  change φ (matEntry U (i j)) = _
  rw [h,affineEntry,map_add,map_add,hev,hev,eval₂_C,eval₂_X,
    Function.comp_apply,i.symm_apply_apply,add_comm]

theorem inverse_continuous {S : Type} [IsTopologicalRing W] [TopologicalSpace B]
    {e : MvPowerSeries S W →ₐ[W] B}
    (he : Topology.IsQuotientMap e)
    {I : Ideal (MvPowerSeries S W)}
    (u : (MvPowerSeries S W ⧸ I) ≃ₐ[W] B)
    (hu : ∀ f, u (Ideal.Quotient.mk _ f) = e f) :
    Continuous u.symm := by
  apply he.continuous_iff.mpr
  have h : u.symm ∘ e = Ideal.Quotient.mk I := by
    funext f
    exact (congrArg u.symm (hu f).symm).trans (u.symm_apply_apply _)
  rw [h]
  exact (QuotientRing.isOpenQuotientMap_mk I).continuous

#print axioms eval_entries
end NewProof.Framed
