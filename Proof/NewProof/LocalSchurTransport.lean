module

public import NewProof.LocalOrbitSplitting
public import NewProof.LocalSchur
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Scalar commutants under an arbitrary embedding of a finite splitting
field in the new residue field. The irreducibility and Maschke arguments
adapt TheOriginalTransportedBlockIsSimpleAndScalarOverTheCommonResidueField433,
here for any finite target field and no fixed embedding of that target. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingCharZero.CHT

variable {E K L Γ ι : Type} [Field E] [Field K] [Field L] [Group Γ]
  [Fintype ι] [DecidableEq ι]

abbrev action (A : Γ →* GL ι E) : Representation E Γ (ι → E) :=
  constituentAsRepresentation (matrixGroupLinearHom.comp A)

theorem schur_simple [IsAlgClosed L] {A : Γ →* GL ι L}
    (hs : IsSimpleModule (MonoidAlgebra L Γ) (action A).asModule) : Schur A := by
  let ρ := action A
  let : Representation.IsIrreducible ρ :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr hs
  intro X h
  have hi (g : Γ) (x : ι → L) : toLin' X (ρ g x) = ρ g (toLin' X x) :=
    DFunLike.congr_fun ((h g).map (toLinAlgEquiv' (R:=L) (n:=ι)).toMonoidHom).eq x
  let F := (toLin' X).intertwiningMap_of_isIntertwiningMap ρ ρ hi
  obtain ⟨c,hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ:=ρ)).2 F
  refine ⟨c,toLin'.injective ?_⟩
  rw [map_smul,toLin'_one]
  exact (congrArg Representation.IntertwiningMap.toLinearMap hc).symm

theorem Schur.linear {A : Γ →* GL ι K} (h : Schur A)
    (F : Module.End K (ι → K)) (hf : ∀ g x, F (action A g x) = action A g (F x)) :
    ∃ c : K, F = c • LinearMap.id := by
  have hF (g : Γ) : Commute (LinearMap.toMatrix' F) (A g).val := by
    have hfg : Commute F (action A g) := LinearMap.ext (hf g)
    have hm := hfg.map (toLinAlgEquiv' (R:=K) (n:=ι)).symm.toMonoidHom
    change Commute (LinearMap.toMatrix' F) (LinearMap.toMatrix' (toLin' (A g).val)) at hm
    rwa [LinearMap.toMatrix'_toLin'] at hm
  obtain ⟨c,hc⟩ := h _ hF
  refine ⟨c,LinearMap.toMatrix'.injective ?_⟩
  rw [hc,map_smul,LinearMap.toMatrix'_id]

theorem Schur.simple [Finite Γ] [NeZero (Nat.card Γ : K)] [Nonempty ι]
    {A : Γ →* GL ι K} (h : Schur A) :
    IsSimpleModule (MonoidAlgebra K Γ) (action A).asModule := by
  let ρ := action A
  let V := ρ.asModule
  let B := MonoidAlgebra K Γ
  let : Nontrivial V := inferInstanceAs (Nontrivial (ι → K))
  apply (isSimpleModule_iff B V).mpr
  apply isSimpleOrder_iff_isAtom_top.mpr
  refine ⟨top_ne_bot,fun S hs => ?_⟩
  by_contra hne
  obtain ⟨U,hu⟩ := exists_isCompl S
  let P : Module.End B V := S.subtype.comp (S.projectionOnto U hu)
  let F := (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).symm P
  obtain ⟨c,hc⟩ := h.linear F.toLinearMap F.isIntertwining
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfix : P x = x := congrArg Subtype.val (Submodule.projectionOnto_apply_left hu ⟨x,hx⟩)
  have hval (y : V) : P y = c • y := DFunLike.congr_fun hc y
  have hz : (c-1) • x = 0 := by rw [sub_smul,one_smul,← hval,hfix,sub_self]
  have he : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx')
  apply hs.ne
  apply top_unique
  intro y _
  have hy : P y = y := by rw [hval,he,one_smul]
  rw [← hy]
  exact (S.projectionOnto U hu y).property

theorem schur_down [Nonempty ι] {A : Γ →* GL ι K} (f : K →+* L)
    (h : Schur ((GeneralLinearGroup.map f).comp A)) : Schur A := by
  intro X hx
  obtain ⟨c,hc⟩ := h (f.mapMatrix X) (fun g => (hx g).map f.mapMatrix)
  let i := Classical.choice (inferInstance : Nonempty ι)
  have hd : f (X i i) = c := by
    simpa using congrArg (fun M : Matrix ι ι L => M i i) hc
  refine ⟨X i i,Matrix.ext fun a b => f.injective ?_⟩
  have he := congrArg (fun M : Matrix ι ι L => M a b) hc
  by_cases hab : a = b
  · subst b
    simpa [hd] using he
  · simpa [one_apply_ne hab] using he

theorem schur_over_finite [IsAlgClosed L] [Nonempty ι] [Finite K]
    (f : E →+* K) (r : E →+* L) (A : Γ →* GL ι E)
    (hs : IsSimpleModule (MonoidAlgebra L Γ)
      (action ((GeneralLinearGroup.map r).comp A)).asModule) :
    Schur ((GeneralLinearGroup.map f).comp A) := by
  let : Algebra E K := f.toAlgebra
  let : Algebra E L := r.toAlgebra
  let : Module.Finite E K := Module.Finite.of_finite
  let : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.of_finite _ _
  let e : K →ₐ[E] L := IsAlgClosed.lift
  have he : e.toRingHom.comp f = r := RingHom.ext (fun x => e.commutes x)
  apply schur_down e.toRingHom
  rw [← MonoidHom.comp_assoc,← GeneralLinearGroup.map_comp,he]
  exact schur_simple hs

end NewProof.Local
