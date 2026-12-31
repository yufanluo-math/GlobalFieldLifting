module

public import NewProof.AuxTameSplit
public import NewProof.AuxTameSaturation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Integral rank of the generator lattice

Adjoin a single scalar to the tangent space. Reading the Frobenius
matrix, the root entry of inertia and that scalar embeds this product
in the full matrix space. Its image contains every matrix multiplied
by the common denominator.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}
    {D y : R} {x : I → Rˣ} {h : i ≠ j}
local notation "M" => Matrix I I R

def read (D : R) (x : I → Rˣ) (h : i ≠ j) (y : R) (P Q : M) :
    (tangent D x h y × R) →ₗ[R] M where
  toFun z := z.1.val false + z.1.val true i j • P + z.2 • Q
  map_add' z w := by
    change (z.1.val false + w.1.val false) +
      (z.1.val true i j + w.1.val true i j) • P + (z.2 + w.2) • Q = _
    rw [add_smul,add_smul]; abel
  map_smul' a z := by
    change a • z.1.val false + (a * z.1.val true i j) • P + (a * z.2) • Q =
      a • (z.1.val false + z.1.val true i j • P + z.2 • Q)
    rw [smul_add,smul_add,smul_smul,smul_smul]

theorem read_injective [IsDomain R] (gap : Gap D x) (hD : D ≠ 0) {P Q : M}
    (hp : P.trace = 0) (hq : Q.trace = 1)
    (ap : alpha i j P = 1) (aq : alpha i j Q = 0) :
    Function.Injective (read D x h y P Q) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨z,t⟩ he
  change z.val false + z.val true i j • P + t • Q = 0 at he
  have ht := congrArg Matrix.trace he
  have ha := congrArg (alpha i j) he
  have tel : t = 0 := by
    simpa only [trace_add,trace_smul,hp,hq,z.property.1,smul_zero,smul_eq_mul,mul_zero,mul_one,
      zero_add,trace_zero] using ht
  have bzero : z.val true i j = 0 := by
    simpa only [map_add,map_smul,ap,aq,z.property.2.1,smul_zero,smul_eq_mul,mul_zero,mul_one,
      zero_add,add_zero,map_zero] using ha
  have hf : z.val false = 0 := by simpa only [bzero,tel,zero_smul,add_zero] using he
  obtain ⟨b,hb⟩ := vertical_root gap hD z.property hf
  have hzero : b = 0 := by simpa [hb,N] using bzero
  refine Prod.ext (Subtype.ext (funext fun k => ?_)) tel
  cases k
  · exact hf
  · exact hb.trans (by rw [hzero,zero_smul]; rfl)

theorem read_range (gap : Gap D x) {P Q : M} (hp : P.trace = 0) (hq : Q.trace = 1)
    (ap : alpha i j P = 1) (aq : alpha i j Q = 0) (A : M) :
    D • A ∈ LinearMap.range (read D x h y P Q) := by
  let H := horizontal i j P Q A
  obtain ⟨ht,ha⟩ := horizontal_mem hp hq ap aq A
  obtain ⟨U,hU⟩ := gap.solve H
  let V := cob (Y h y) U
  let b := D * alpha i j A - V i j
  let z := pair (D • H) (V + b • N i j)
  have hz : z ∈ tangent D x h y := by
    refine ⟨?_,?_,D • U,D*b,?_,?_⟩
    · change (D • H).trace = 0
      rw [trace_smul,show H.trace = 0 from ht,smul_zero]
    · change alpha i j (D • H) = 0
      rw [map_smul,show alpha i j H = 0 from ha,smul_zero]
    · intro a c hac
      rw [map_smul,Matrix.smul_apply,hU a c hac]
      rfl
    · change D • (V + b • N i j) = _
      rw [smul_add,smul_smul,map_smul]
  refine ⟨(⟨z,hz⟩,D * A.trace),?_⟩
  have hb : z true i j = D * alpha i j A := by
    change (V + b • N i j : M) i j = _
    simp [N,b]
  change D • H + z true i j • P + (D * A.trace) • Q = _
  rw [hb,← smul_smul,← smul_smul,← smul_add,← smul_add]
  change D • (A - alpha i j A • P - A.trace • Q + alpha i j A • P + A.trace • Q) = _
  congr 1
  abel

theorem tangent_rank [IsDomain R] [IsPrincipalIdealRing R]
    (gap : Gap D x) (hD : D ≠ 0) (h : i ≠ j) (y : R) :
    Module.finrank R (tangent D x h y) = Fintype.card I ^ 2 - 1 := by
  obtain ⟨P,Q,hp,hq,ap,aq⟩ := split_functionals (R := R) h
  let f := read D x h y P Q
  have hf : Function.Injective f := read_injective gap hD hp hq ap aq
  let g : M →ₗ[R] LinearMap.range f :=
    (D • LinearMap.id).codRestrict _ (fun A => read_range gap hp hq ap aq A)
  have hg : Function.Injective g := fun _ _ e =>
    smul_right_injective M hD (congrArg Subtype.val e)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hge := LinearMap.finrank_le_finrank_of_injective hg
  rw [← (LinearEquiv.ofInjective f hf).finrank_eq] at hge
  have heq := le_antisymm hle hge
  rw [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one] at heq
  rw [sq,← heq,Nat.add_sub_cancel]

#print axioms tangent_rank
end NewProof.AuxTame
