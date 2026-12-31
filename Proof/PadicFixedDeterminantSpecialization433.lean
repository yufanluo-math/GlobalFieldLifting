module
public import Mathlib

public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix MvPowerSeries

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

universe u v w

variable {σ : Type u} {W : Type v} {O : Type w} [CommRing W] [CommRing O]

section Matrices

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {n G : Type*} [Fintype n] [DecidableEq n] [Group G]

/-- A change of coefficients preserves the literal representation and
its fixed determinant, including on the framed matrix entries. -/
theorem map_representation_determinant (a : A →+* B) (ρ : G →* GL n A)
    (ψ : G →* Aˣ) (hψ : GeneralLinearGroup.det.comp ρ = ψ) :
    GeneralLinearGroup.det.comp ((GeneralLinearGroup.map a).comp ρ) = (Units.map a).comp ψ := by
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.det (GeneralLinearGroup.map a (ρ g)) = Units.map a (ψ g)
  rw [GeneralLinearGroup.map_det, ← DFunLike.congr_fun hψ g]
  rfl

/-- Composition of coefficient changes for a literal framed matrix
representation. -/
theorem map_representation_comp (a : A →+* B) (b : B →+* C) (ρ : G →* GL n A) :
    (GeneralLinearGroup.map b).comp ((GeneralLinearGroup.map a).comp ρ) =
      (GeneralLinearGroup.map (b.comp a)).comp ρ := by
  ext g i j
  rfl

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G] [ContinuousInv G]

theorem map_representation_continuous (a : A →+* B) (ha : Continuous a)
    (ρ : G →* GL n A) (hρ : Continuous ρ) :
    Continuous ((GeneralLinearGroup.map a).comp ρ) := by
  apply Continuous.of_coeHom_comp
  change Continuous (fun g : G => (ρ g : Matrix n n A).map a)
  exact (Units.continuous_val.comp hρ).matrix_map ha

end Matrices

section Evaluation

variable [UniformSpace W] [IsTopologicalRing W] [IsUniformAddGroup W]
variable [UniformSpace O] [IsTopologicalRing O] [IsUniformAddGroup O]
variable [CompleteSpace O] [T2Space O] [IsLinearTopology O O]
variable (ι : W →+* O) (cι : Continuous ι)
variable (a : σ → O) (ha : HasEval a)

variable {J : Type*} (f : J → MvPowerSeries σ W)

local notation "A" => MvPowerSeries σ W ⧸ Ideal.span (Set.range f)

/-- Specialize a power series presentation at a solution of its defining
equations, as a ring map on the actual quotient. -/
def specialize (hf : ∀ j, eval₂ ι a (f j) = 0) : A →+* O :=
  Ideal.Quotient.lift _ (eval₂Hom cι ha) fun x hx => by
    have hker : Ideal.span (Set.range f) ≤ RingHom.ker (eval₂Hom cι ha) :=
      Ideal.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        apply RingHom.mem_ker.mpr
        rw [coe_eval₂Hom]
        exact hf j)
    exact RingHom.mem_ker.mp (hker hx)

@[simp] theorem specialize_mk (hf : ∀ j, eval₂ ι a (f j) = 0) (x : MvPowerSeries σ W) :
    specialize ι cι a ha f hf (Ideal.Quotient.mk _ x) = eval₂ ι a x := by
  simp only [specialize, Ideal.Quotient.lift_mk, coe_eval₂Hom]

@[simp] theorem specialize_coeff (hf : ∀ j, eval₂ ι a (f j) = 0) (x : W) :
    specialize ι cι a ha f hf (Ideal.Quotient.mk _ (MvPowerSeries.C (σ := σ) (R := W) x)) = ι x := by
  rw [specialize_mk, eval₂_C]

theorem specialize_continuous [TopologicalSpace A]
    (hquot : Topology.IsQuotientMap (Ideal.Quotient.mk (Ideal.span (Set.range f))))
    (hf : ∀ j, eval₂ ι a (f j) = 0) :
    Continuous (specialize ι cι a ha f hf) := by
  apply hquot.continuous_iff.mpr
  simpa only [Function.comp_def, specialize_mk] using continuous_eval₂ cι ha

variable {T : Type*} [CommRing T] [TopologicalSpace T] [T2Space T]
variable (red : O →+* T) (cred : Continuous red)

include cred in
/-- If a specialization sends all variables to zero modulo a quotient,
its reduction is the reduced constant term. The proof works on the
entire power-series ring, by polynomial density and continuity. -/
theorem red_eval_eq_constant (ha0 : ∀ i, red (a i) = 0) :
    red.comp (eval₂Hom cι ha) = (red.comp ι).comp (MvPowerSeries.constantCoeff (σ := σ) (R := W)) := by
  apply RingHom.ext
  have hav : Continuous (eval₂Hom cι ha) := by rw [coe_eval₂Hom]; exact continuous_eval₂ cι ha
  have hL : Continuous (red.comp (eval₂Hom cι ha)) := cred.comp hav
  have hR : Continuous ((red.comp ι).comp (MvPowerSeries.constantCoeff (σ := σ) (R := W))) :=
    (cred.comp cι).comp (MvPowerSeries.WithPiTopology.continuous_constantCoeff (R := W))
  have h : (red.comp (eval₂Hom cι ha)).comp MvPolynomial.coeToMvPowerSeries.ringHom =
      ((red.comp ι).comp (MvPowerSeries.constantCoeff (σ := σ) (R := W))).comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_C, coe_eval₂Hom, eval₂_C, constantCoeff_C]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X, coe_eval₂Hom, eval₂_X, constantCoeff_X, ha0 i, map_zero]
  have e := (MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (σ := σ) (R := W)).equalizer hL hR
    (funext (fun Q => DFunLike.congr_fun h Q))
  exact congrFun e

include cι ha cred in
/-- A formal point of the framed fixed-determinant presentation yields a
continuous characteristic-zero representation with the prescribed
determinant. After reduction, the fixed frame is the given residual
frame whenever the variables vanish and the coefficients factor
through the residual coefficient field. -/
theorem specialize_framed_fixed_determinant {G n k : Type*}
    [Group G] [TopologicalSpace G] [ContinuousInv G] [Fintype n] [DecidableEq n] [Field k]
    [TopologicalSpace A]
    (hquot : Topology.IsQuotientMap (Ideal.Quotient.mk (Ideal.span (Set.range f))))
    (hf : ∀ j, eval₂ ι a (f j) = 0)
    (ψ : G →* Wˣ) (U : G →* GL n A) (cU : Continuous U)
    (hψ : GeneralLinearGroup.det.comp U =
      (Units.map ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp (MvPowerSeries.C (σ := σ) (R := W)))).comp ψ)
    (resW : W →+* k) (res : A →+* k) (sec : k →+* T)
    (hres : res.comp (Ideal.Quotient.mk (Ideal.span (Set.range f))) =
      resW.comp (MvPowerSeries.constantCoeff (σ := σ) (R := W)))
    (hcoeff : red.comp ι = sec.comp resW) (ha0 : ∀ i, red (a i) = 0)
    (barρ : G →* GL n k) (hbar : (GeneralLinearGroup.map res).comp U = barρ) :
    ∃ ρ : G →* GL n O, Continuous ρ ∧
      GeneralLinearGroup.det.comp ρ = (Units.map ι).comp ψ ∧
        (GeneralLinearGroup.map red).comp ρ = (GeneralLinearGroup.map sec).comp barρ := by
  let S := specialize ι cι a ha f hf
  let ρ := (GeneralLinearGroup.map S).comp U
  refine ⟨ρ, map_representation_continuous S (specialize_continuous ι cι a ha f hquot hf) U cU, ?_, ?_⟩
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det (GeneralLinearGroup.map S (U g)) = Units.map ι (ψ g)
    have hd := DFunLike.congr_fun hψ g
    change GeneralLinearGroup.det (U g) =
      Units.map ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp (MvPowerSeries.C (σ := σ) (R := W))) (ψ g) at hd
    rw [GeneralLinearGroup.map_det, hd]
    apply Units.ext
    exact specialize_coeff ι cι a ha f hf (ψ g).val
  · have hs : red.comp S = sec.comp res := by
      apply RingHom.ext
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have he := DFunLike.congr_fun (red_eval_eq_constant ι cι a ha red cred ha0) x
      have hr := DFunLike.congr_fun hres x
      change red (eval₂Hom cι ha x) = (red.comp ι) (MvPowerSeries.constantCoeff (σ := σ) (R := W) x) at he
      change res (Ideal.Quotient.mk _ x) = resW (MvPowerSeries.constantCoeff (σ := σ) (R := W) x) at hr
      change red (S (Ideal.Quotient.mk _ x)) = sec (res (Ideal.Quotient.mk _ x))
      rw [specialize_mk, hr, ← coe_eval₂Hom cι ha, he, hcoeff]
      rfl
    change (GeneralLinearGroup.map red).comp ((GeneralLinearGroup.map S).comp U) = _
    rw [map_representation_comp, hs, ← map_representation_comp, hbar]

end Evaluation

#print axioms map_representation_determinant
#print axioms map_representation_comp
#print axioms map_representation_continuous
#print axioms specialize_continuous
#print axioms red_eval_eq_constant
#print axioms specialize_framed_fixed_determinant

end LiftingCharZero.PadicFixedDeterminant
