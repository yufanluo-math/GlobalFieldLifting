module

public import NewProof.FramedDescent
public import NFChart

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A transverse arc on the descended presentation

Choose the minor in the enlarged residue field. The proof that it
survives coefficient descent uses only the product rule, contraction and
generation of the two relation ideals. The curve and its parameter can
then be chosen over a finite extension of the original residue field.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries RingTheory.Sequence LiftingCharZero.PadicFixedDeterminant
  LiftingCharZero.FormalArc

variable {W S k L σ : Type} [CommRing W] [CommRing S] [Field k] [Field L]
    [Algebra W S] [Algebra k L] [IsLocalRing S] [IsLocalHom (algebraMap W S)]
    [Module.Free W S] [Module.Finite W S] [Finite k] [Finite L] [Fintype σ]
    {b : ℕ}

/-- Reindex the transverse arc by the selected columns. -/
theorem arc_selected (red : W →+* k) (F : Fin b → MvPowerSeries σ W)
    (P : Ideal (MvPowerSeries σ k)) [P.IsPrime]
    (hP : P = Ideal.span (Set.range fun j => MvPowerSeries.map red (F j)))
    (a : Fin b ↪ σ) (ha : MvPowerSeries.map red (partials a F).det ∉ P) :
    TransverseReduction red F := by
  classical
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : CharP k p := ⟨ringChar.spec k⟩
  let Δ := selectedJacobianMinor a F
  obtain ⟨l,fl,fin,ι,x,hx,he,hΔ⟩ := exists_transverse_formal_arc (p := p)
    (fun j => MvPowerSeries.map red (F j)) (MvPowerSeries.map red Δ) P hP ha
  let E := selectedColumnsEquiv433 a
  let y := x ∘ E
  let G (j : Fin b) := renameEquiv W E.symm (F j)
  have hy (j) : PowerSeries.constantCoeff (y j) = 0 := hx (E j)
  have hyx : y ∘ E.symm = x := by funext i; simp [y,Function.comp_apply]
  have heval (f : MvPowerSeries σ W) :
      evalAlongArc ι y (MvPowerSeries.map red (renameEquiv W E.symm f)) =
        evalAlongArc ι x (MvPowerSeries.map red f) := by
    rw [show MvPowerSeries.map red (renameEquiv W E.symm f) =
      renameEquiv k E.symm (MvPowerSeries.map red f) from (rename_map E.symm red f).symm,
      evalAlongArc_renameEquiv433 E.symm ι y hy,hyx]
  refine ⟨a,l,fl,fin,ι,y,hy,fun j => (heval (F j)).trans (he j),?_⟩
  change evalAlongArc ι y (MvPowerSeries.map red (selectedJacobianMinor Sum.inl G)) ≠ 0
  have hm : selectedJacobianMinor Sum.inl G = renameEquiv W E.symm Δ :=
    (rename_selectedJacobianMinor_to_active_columns433 a F).symm
  rwa [hm,heval]

theorem descend_arc (red : W →+* k) (red' : S →+* L)
    (h : red'.comp (algebraMap W S) = (algebraMap k L).comp red)
    (J : Ideal (MvPowerSeries σ W))
    (T : Fin b → MvPowerSeries σ S)
    (he : J.map (MvPowerSeries.map (algebraMap W S)) = Ideal.span (Set.range T))
    (hp : (Ideal.span (Set.range fun j => MvPowerSeries.map red' (T j))).IsPrime)
    (hr : IsRegular (MvPowerSeries σ L) (List.ofFn fun j => MvPowerSeries.map red' (T j))) :
    ∃ F : Fin b → MvPowerSeries σ W, J = Ideal.span (Set.range F) ∧
      (J.map (MvPowerSeries.map red)).IsPrime ∧ TransverseReduction red F := by
  obtain ⟨a,hm⟩ := exists_special_fibre_formal_jacobian_minor_direct433
    (fun j => MvPowerSeries.map red' (T j)) hr
  obtain ⟨F,hF,hprime,hminor⟩ := descend_presentation red red' h J T he hp a hm
  refine ⟨F,hF,hprime,arc_selected red F _ ?_ a hminor⟩
  rw [hF,image_family]

#print axioms descend_arc
end NewProof.Framed
