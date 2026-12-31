module

public import BufferedHighDefectToFirstCoefficient433

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix CategoryTheory GroundTheory.ProfCoh
attribute [local instance 2000] Rep.hV2
set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option maxSynthPendingDepth 1

variable {R I G : Type} [CommRing R] [Fintype I] [DecidableEq I] [Group G]
  (π : R) (b t : ℕ) (ht : 1 ≤ t)

/-- These are the two matrix jets used to compute the buffered sequence
and the actual high-to-residual compact obstruction. -/
structure BufferedObstructionMatrixWindows433 where
  middle : G →* GL I (PrincipalAdicQuotient π (b+1))
  high : G →* GL I (PrincipalAdicQuotient π t)
  compatibility : ∀ g, GeneralLinearGroup.map (principalAdicReduce π ht) (high g) =
    GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_left 1 b)) (middle g)

local notation "Data" => BufferedObstructionMatrixWindows433 (I := I) (G := G) π b t ht
local notation "drop" => bufferedMatrixDrop433 (I := I) (principalAdicIdeal π)

def bufferedObstructionWindowsOfLayer433 {m : ℕ} (hm : b+1 ≤ m) (h : t ≤ m)
    (P : G →* GL I (PrincipalAdicQuotient π m)) : Data where
  middle := ((drop) hm).comp P
  high := ((drop) h).comp P
  compatibility g := (bufferedMatrixDrop433_comp (principalAdicIdeal π) ht h (P g)).trans
    (bufferedMatrixDrop433_comp (principalAdicIdeal π) (Nat.le_add_left 1 b) hm (P g)).symm

/-- On these two jets the reduction and inclusion belong to the same
coefficient diagram for the *entire* Tate construction. -/
def bufferedHighToFirstFromWindows433 (D : Data) :
    traceZeroRep D.high ⟶ (principalTraceZeroRepSequence π b 1 D.middle).X₁ := by
  let f := traceZeroRepMap (principalAdicReduce π ht) D.high
  refine Rep.ofHom ⟨f.hom.toLinearMap,fun g => LinearMap.ext fun x => ?_⟩
  refine (Rep.hom_comm_apply f g x).trans ?_
  change traceZeroConjugation ((drop) ht (D.high g)) (f.hom x) =
    traceZeroConjugation ((drop) (Nat.le_add_left 1 b) (D.middle g)) (f.hom x)
  exact congrArg (fun A => traceZeroConjugation A (f.hom x)) (D.compatibility g)

theorem bufferedHighToFirstFromWindows_eq_actual433 {m : ℕ} (hm : b+1 ≤ m) (h : t ≤ m)
    (P : G →* GL I (PrincipalAdicQuotient π m)) :
    bufferedHighToFirstFromWindows433 π b t ht (bufferedObstructionWindowsOfLayer433 π b t ht hm h P) =
      bufferedHighDefectToFirstCoefficient433 π b hm h ht P := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  exact LinearMap.ext fun _ => rfl

/-- Two different heights with the same protected jet have equal
windows, hence the same full arithmetic condition on the coefficient
sequence, its local submodules and its compact obstruction map. -/
theorem bufferedObstructionWindows_eq_of_protected_jet433 {m n r : ℕ}
    (wr : b+1 ≤ r) (tr : t ≤ r) (rm : r ≤ m) (rn : r ≤ n)
    (P : G →* GL I (PrincipalAdicQuotient π m)) (Q : G →* GL I (PrincipalAdicQuotient π n))
    (same : ∀ g, (drop) rm (P g) = (drop) rn (Q g)) :
    bufferedObstructionWindowsOfLayer433 π b t ht (wr.trans rm) (tr.trans rm) P =
      bufferedObstructionWindowsOfLayer433 π b t ht (wr.trans rn) (tr.trans rn) Q := by
  have lower {w : ℕ} (h : w ≤ r) (g : G) :
      (drop) (h.trans rm) (P g) = (drop) (h.trans rn) (Q g) :=
    (bufferedMatrixDrop433_comp (principalAdicIdeal π) h rm (P g)).symm.trans
      ((congrArg ((drop) h) (same g)).trans (bufferedMatrixDrop433_comp (principalAdicIdeal π) h rn (Q g)))
  have mid : ((drop) (wr.trans rm)).comp P = ((drop) (wr.trans rn)).comp Q := MonoidHom.ext (lower wr)
  have high : ((drop) (tr.trans rm)).comp P = ((drop) (tr.trans rn)).comp Q := MonoidHom.ext (lower tr)
  unfold bufferedObstructionWindowsOfLayer433
  congr

#print axioms bufferedObstructionWindowsOfLayer433
#print axioms bufferedHighToFirstFromWindows433
#print axioms bufferedHighToFirstFromWindows_eq_actual433
#print axioms bufferedObstructionWindows_eq_of_protected_jet433
end LiftingAudit
