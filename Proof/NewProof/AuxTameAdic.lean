module

public import NewProof.AuxTameReduction
public import NewProof.LocalGenerators

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reduction of matrices and division of small differences
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix LiftingAudit
variable {I R S : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]
    {π : R} {r s : ℕ}

abbrev red (π : R) (r : ℕ) : GL I R →* GL I (PrincipalAdicQuotient π r) :=
  GeneralLinearGroup.map (principalAdicMk π r)

abbrev readM (π : R) (r : ℕ) : Matrix I I R →+* Matrix I I (PrincipalAdicQuotient π r) :=
  (principalAdicMk π r).mapMatrix

theorem map_cob (f : R →+* S) (V : GL I R) (A : Matrix I I R) :
    f.mapMatrix (cob V A) = cob (GeneralLinearGroup.map f V) (f.mapMatrix A) := by
  change f.mapMatrix (A - V.val * A * V⁻¹.val) =
    f.mapMatrix A - (GeneralLinearGroup.map f V).val * f.mapMatrix A *
      (GeneralLinearGroup.map f V)⁻¹.val
  rw [map_sub,map_mul,map_mul,← map_inv]
  rfl

theorem scalar_eq {a b : R} :
    principalAdicMk π r a = principalAdicMk π r b ↔ π^r ∣ a-b := by
  rw [principalAdicMk,Ideal.Quotient.eq,principalAdicIdeal,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem scalar_zero {a : R} : principalAdicMk π r a = 0 ↔ π^r ∣ a := by
  rw [← map_zero (principalAdicMk π r),scalar_eq,sub_zero]

theorem red_weaken {U V : GL I R} (h : r ≤ s)
    (he : red π s U = red π s V) : red π r U = red π r V := by
  apply GeneralLinearGroup.ext
  intro a b
  exact congrArg (principalAdicReduce π h) ((GeneralLinearGroup.ext_iff _ _).mp he a b)

theorem red_one_weaken {U : GL I R} (h : r ≤ s)
    (he : red π s U = 1) : red π r U = 1 := by
  rw [← map_one (red (I := I) π s)] at he
  exact (red_weaken h he).trans (map_one _)

theorem divided_diff {A B : Matrix I I R}
    (he : readM π (s+r) A = readM π (s+r) B) :
    ∃ C : Matrix I I R, A - B = π^s • C ∧ readM π r C = 0 := by
  have hh (i j : I) : π^(s+r) ∣ A i j - B i j :=
    scalar_eq.mp (congrArg (fun Z => Z i j) he)
  choose z hz using hh
  let C := Matrix.of fun i j => π^r * z i j
  refine ⟨C,?_,?_⟩
  · ext i j
    change A i j - B i j = π^s * (π^r * z i j)
    rw [hz,pow_add,mul_assoc]
  · ext i j
    exact scalar_zero.mpr ⟨z i j,rfl⟩

theorem divided_cob {U V : GL I R}
    (he : red π (s+r) U = red π (s+r) V) (A : Matrix I I R) :
    ∃ C : Matrix I I R, cob U A - cob V A = π^s • C ∧ readM π r C = 0 := by
  apply divided_diff
  unfold readM
  rw [map_cob,map_cob]
  exact congrArg (fun M => cob M _) he

#print axioms divided_cob
end NewProof.AuxTame
