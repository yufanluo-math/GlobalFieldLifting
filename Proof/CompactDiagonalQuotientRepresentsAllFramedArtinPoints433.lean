module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactDiagonalQuotientUniversalMatrices433
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing

universe u

variable {S k : Type u} [CommRing S] [Field k]

/-- Artin targets with specified residue and scalar maps in the original frame. -/
structure FramedArtinTarget433 (rS : S →+* k) where
  carrier : Type u
  [ring : CommRing carrier]
  [localRing : IsLocalRing carrier]
  [artinian : IsArtinianRing carrier]
  [algebra : Algebra S carrier]
  [topology : TopologicalSpace carrier]
  [discrete : DiscreteTopology carrier]
  residue : carrier →+* k
  ker_residue : RingHom.ker residue = maximalIdeal carrier
  surj_residue : Function.Surjective residue
  scalar_residue : residue.comp (algebraMap S carrier) = rS

attribute [instance] FramedArtinTarget433.ring FramedArtinTarget433.localRing
  FramedArtinTarget433.artinian FramedArtinTarget433.algebra FramedArtinTarget433.topology
  FramedArtinTarget433.discrete

variable {G ι P : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] [DecidableEq ι] [CommRing P] [Algebra S P]
  [TopologicalSpace P] [IsTopologicalRing P] [CompactSpace P]

abbrev FramedArtinLift433 {rS : S →+* k} (A : FramedArtinTarget433 rS)
    (barρ : G →* GL ι k) :=
  {ρ : G →* GL ι A.carrier // Continuous ρ ∧ (GeneralLinearGroup.map A.residue).comp ρ = barρ}

/-- Take the common quotient over every Artin point. A universal
evaluation of the generator matrices then gives Artin representability
on the original group. The hypotheses concern evaluations on the
generator matrices, and the conclusion concerns the entire representation. -/
theorem compactDiagonalQuotient_representsFramedArtin433
    (rS : S →+* k) (rP : P →+* k) (barρ : G →* GL ι k) (cbar : IsLocallyConstant barρ)
    (T : Finset G) (K : Subgroup G)
    (dense : (Subgroup.closure ((T : Set G) ∪ (K : Set G))).topologicalClosure = ⊤)
    (trivial : ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
      ∀ g ∈ K, ρ.val g = 1)
    (M : T → GL ι P)
    (evaluate : ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
      ∃! f : P →ₐ[S] A.carrier, Continuous f ∧
        A.residue.comp f.toRingHom = rP ∧
        ∀ t : T, GeneralLinearGroup.map f.toRingHom (M t) = ρ.val t.val) :
    ∃ (I : Ideal P) (rQ : (P ⧸ I) →+* k) (U : G →* GL ι (P ⧸ I)),
      rQ.comp (Ideal.Quotient.mk I) = rP ∧ Continuous U ∧
      (GeneralLinearGroup.map rQ).comp U = barρ ∧
      (∀ t : T, U t.val = GeneralLinearGroup.map (Ideal.Quotient.mk I) (M t)) ∧
      ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
        ∃! f : (P ⧸ I) →ₐ[S] A.carrier, Continuous f ∧
          A.residue.comp f.toRingHom = rQ ∧
          (GeneralLinearGroup.map f.toRingHom).comp U = ρ.val := by
  classical
  let J := Σ A : FramedArtinTarget433 rS, FramedArtinLift433 A barρ
  let chosen (j : J) : P →ₐ[S] j.1.carrier := (evaluate j.1 j.2).exists.choose
  have hchosen (j : J) := (evaluate j.1 j.2).exists.choose_spec
  let read (j : J) := (chosen j).toRingHom
  let ρ (j : J) := j.2.val
  let I := diagonalEvaluationIdeal433 read
  let Q := P ⧸ I
  let q : P →ₐ[S] Q := Ideal.Quotient.mkₐ S I
  let e := diagonalQuotientRead433 read
  obtain ⟨U, ⟨cU, hU⟩, _⟩ := compactDiagonalQuotient_universalMatrices433 read
    (fun j => (hchosen j).1) ρ (fun j => j.2.property.1) T K dense
    (fun g hg => ⟨M ⟨g, hg⟩, fun j => (hchosen j).2.2 ⟨g, hg⟩⟩)
    (fun g hg j => trivial j.1 j.2 g hg)
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let : Algebra S k := rS.toAlgebra
  let A₀ : FramedArtinTarget433 rS := {
    carrier := k
    residue := RingHom.id k
    ker_residue := ((RingHom.injective_iff_ker_eq_bot (RingHom.id k)).mp
      (fun _ _ eq => eq)).trans (maximalIdeal_eq_bot (R := k)).symm
    surj_residue := fun x => ⟨x, rfl⟩
    scalar_residue := rfl
  }
  let j₀ : J := ⟨A₀, ⟨barρ, cbar.continuous, rfl⟩⟩
  let rQ : Q →+* k := e j₀
  have hqres : rQ.comp q.toRingHom = rP := (hchosen j₀).2.1
  have hM (t : T) : U t.val = GeneralLinearGroup.map q.toRingHom (M t) := by
    apply diagonalQuotientRead_GL_injective433 read
    funext j
    change GeneralLinearGroup.map (e j) (U t.val) =
      GeneralLinearGroup.map (e j) (GeneralLinearGroup.map (Ideal.Quotient.mk I) (M t))
    rw [diagonalQuotientRead_GL_map433]
    exact (DFunLike.congr_fun (hU j) t.val).trans ((hchosen j).2.2 t).symm
  refine ⟨I, rQ, U, hqres, cU, hU j₀, hM, ?_⟩
  intro A point
  let j : J := ⟨A, point⟩
  let f : Q →ₐ[S] A.carrier := { e j with commutes' := (chosen j).commutes }
  have hquot := (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap
  have cf : Continuous f := hquot.continuous_iff.mpr (hchosen j).1
  have f_res : A.residue.comp f.toRingHom = rQ := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (DFunLike.congr_fun (hchosen j).2.1 y).trans (DFunLike.congr_fun hqres y).symm
  refine ⟨f, ⟨cf, f_res, hU j⟩, ?_⟩
  rintro g ⟨cg, gres, gU⟩
  have gg : g.comp q = chosen j := by
    apply (evaluate A point).unique ?_ (hchosen j)
    refine ⟨cg.comp hquot.continuous, ?_, ?_⟩
    · change A.residue.comp (g.toRingHom.comp q.toRingHom) = rP
      rw [← RingHom.comp_assoc, gres, hqres]
    · intro t
      change GeneralLinearGroup.map (g.toRingHom.comp q.toRingHom) (M t) = point.val t.val
      rw [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply, ← hM]
      exact DFunLike.congr_fun gU t.val
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (g.comp q) y = (chosen j) y
  exact DFunLike.congr_fun gg y

#print axioms compactDiagonalQuotient_representsFramedArtin433

end LiftingCharZero.PadicFixedDeterminant
