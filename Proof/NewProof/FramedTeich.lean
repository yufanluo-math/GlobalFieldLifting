module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The Teichmüller character and the cyclotomic residue identification

A given residual section of the Witt inclusion is forced to be bijective
by generation of the order by the shifted cyclotomic coordinate. This
identifies the section appearing in the smooth point with the one used
for the determinant at all the other places.
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing Matrix

variable {p : ℕ} [Fact p.Prime] {k L O E G n : Type*} [Field k] [Field L]
    [Group G] [Fintype n] [DecidableEq n] [CommRing O] [IsLocalRing O] [Field E]

def teichDet (p : ℕ) [Fact p.Prime] (β : G →* GL n k) : G →* (WittVector p k)ˣ :=
  (Units.map (WittVector.teichmuller p)).comp (GeneralLinearGroup.det.comp β)

theorem teichDet_locally_constant [TopologicalSpace G] (p : ℕ) [Fact p.Prime]
    {β : G →* GL n k} (h : IsLocallyConstant β) : IsLocallyConstant (teichDet p β) :=
  (h.comp GeneralLinearGroup.det).comp (Units.map (WittVector.teichmuller p))

theorem teichDet_reduction (p : ℕ) [Fact p.Prime] (β : G →* GL n k) :
    GeneralLinearGroup.det.comp β =
      (Units.map (WittVector.constantCoeff : WittVector p k →+* k).toMonoidHom).comp (teichDet p β) :=
  MonoidHom.ext fun _ => Units.ext (WittVector.teichmuller_coeff_zero p _).symm

variable [CharP L p] [Algebra (WittVector p L) E]
    {inc : WittVector p L →+* O} {secL : L →+* ResidueField O}

theorem cyclotomic_residue_surjective {ζ : E} {m : ℕ} {π : O}
    (hsec : (residue O).comp inc = secL.comp WittVector.constantCoeff)
    (j : O →+* E) (hj : Function.Injective j)
    (hinc : ∀ w, j (inc w) = algebraMap (WittVector p L) E w)
    (hπ : j π = ζ - 1) (hζ : ζ ^ (p ^ m) = 1)
    (hgen : ∀ x, j x ∈ Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E)) :
    Function.Surjective secL := by
  let : CharP (ResidueField O) p := charP_of_injective_ringHom secL.injective p
  have hp : (π + 1) ^ (p ^ m) = 1 := by
    apply hj
    rw [map_pow,map_add,hπ,map_one,sub_add_cancel,hζ]
  have hzero : residue O π = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ m)
    have hh := congrArg (residue O) hp
    rw [map_pow,map_add,map_one,add_pow_char_pow,one_pow] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  let D := secL.range.comap (residue O)
  let U : Subalgebra (WittVector p L) E := {
    toSubsemiring := (D.map j).toSubsemiring
    algebraMap_mem' := fun w =>
      ⟨inc w,⟨WittVector.constantCoeff w,(DFunLike.congr_fun hsec w).symm⟩,hinc w⟩
  }
  have hsub : Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E) ≤ U := by
    apply Algebra.adjoin_le
    rintro _ (rfl : _ = ζ - 1)
    exact ⟨π,⟨0,(map_zero secL).trans hzero.symm⟩,hπ⟩
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective (R := O) y
  have hx : j x ∈ D.map j := hsub (hgen x)
  obtain ⟨x',hh,he⟩ := hx
  exact hj he ▸ hh

omit [CharP L p] in
theorem teich_section
    (hsec : (residue O).comp inc = secL.comp WittVector.constantCoeff)
    (hs : Function.Surjective secL) :
    ∃ (er : ResidueField O ≃+* L) (θ : (ResidueField O)ˣ →* Oˣ),
      (∀ a, er (secL a) = a) ∧
      (∀ u, Units.map (residue O).toMonoidHom (θ u) = u) ∧
      (∀ u : Lˣ, (θ (Units.map secL.toMonoidHom u)).val =
        inc (WittVector.teichmuller p u.val)) ∧
      ∀ (a : k →+* L) (β : G →* GL n k),
        (Units.map (inc.comp (WittVector.map a))).comp (teichDet p β) =
          θ.comp ((Units.map (secL.comp a)).comp (GeneralLinearGroup.det.comp β)) := by
  let e := RingEquiv.ofBijective secL ⟨secL.injective,hs⟩
  let θ := Units.map (inc.toMonoidHom.comp
    ((WittVector.teichmuller p).comp e.symm.toRingHom.toMonoidHom))
  refine ⟨e.symm,θ,fun a => e.symm_apply_apply a,?_,?_,?_⟩
  · intro u
    apply Units.ext
    change residue O (inc (WittVector.teichmuller p (e.symm u.val))) = u.val
    rw [show residue O (inc _) = _ from DFunLike.congr_fun hsec _]
    change e (WittVector.constantCoeff _) = u.val
    exact (congrArg e (WittVector.teichmuller_coeff_zero p (e.symm u.val))).trans
      (e.apply_symm_apply _)
  · intro u
    change inc (WittVector.teichmuller p (e.symm (e u.val))) = _
    rw [e.symm_apply_apply]
  · intro a β
    apply MonoidHom.ext
    intro g
    apply Units.ext
    let d := (GeneralLinearGroup.det (β g)).val
    change inc (WittVector.map a (WittVector.teichmuller p d)) =
      inc (WittVector.teichmuller p (e.symm (e (a d))))
    rw [WittVector.map_teichmuller,e.symm_apply_apply]

#print axioms cyclotomic_residue_surjective
#print axioms teich_section
end NewProof.Framed
