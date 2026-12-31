module

public import NewProof.LocalPrimeToP
public import Mathlib.RingTheory.Henselian

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! From scalar commutant to invertible dimension, and then to the scalar
commutant of the integral lift. The averaging and division arguments adapt
the elementary calculations from MainNumberFiveSecondTameConstituent433.
The principal-unit root calculation adapts PrincipalUnitRoots. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing
variable {Γ R ι : Type} [Group Γ] [CommRing R] [Fintype ι] [DecidableEq ι]

def Schur (P : Γ →* GL ι R) : Prop :=
  ∀ X : Matrix ι ι R, (∀ g, Commute X (P g).val) → ∃ b : R, X = b • 1

section Average
variable [Fintype Γ]

def intertwiner (P Q : Γ →* GL ι R) (X : Matrix ι ι R) :=
  ∑ g : Γ, (Q g).val * X * (P g)⁻¹.val

theorem intertwiner_commutes (P Q : Γ →* GL ι R) (X : Matrix ι ι R) (g : Γ) :
    (Q g).val * intertwiner P Q X = intertwiner P Q X * (P g).val := by
  have h : (Q g).val * intertwiner P Q X * (P g)⁻¹.val = intertwiner P Q X := by
    unfold intertwiner
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    simp only [Equiv.coe_mulLeft,map_mul,_root_.mul_inv_rev,Units.val_mul,mul_assoc]
  have he := congrArg (fun Y => Y * (P g).val) h
  change (Q g).val * intertwiner P Q X * (P g)⁻¹.val * (P g).val = _ at he
  rwa [mul_assoc ((Q g).val * intertwiner P Q X),Units.inv_mul,mul_one] at he

theorem Schur.dimension {P : Γ →* GL ι R} (h : Schur P) (i : ι)
    (hu : IsUnit (Fintype.card Γ:R)) : IsUnit (Fintype.card ι:R) := by
  let X := single i i (1:R)
  have ht : X.trace = 1 := by simp [X]
  let S := intertwiner P P X
  obtain ⟨b,hb⟩ := h S (fun g => (intertwiner_commutes P P X g).symm)
  have trS : S.trace = (Fintype.card Γ:R) := by
    have term (g : Γ) : trace ((P g).val*X*(P g)⁻¹.val) = 1 := by
      rw [trace_mul_comm,← mul_assoc,Units.inv_mul,one_mul,ht]
    change (traceLinearMap ι R R) (∑ g : Γ, (P g).val*X*(P g)⁻¹.val) = _
    rw [map_sum]
    change (∑ g : Γ, trace ((P g).val*X*(P g)⁻¹.val)) = _
    simp only [term,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [hb,trace_smul,trace_one,smul_eq_mul] at trS
  exact isUnit_of_mul_isUnit_right (trS.symm ▸ hu)

end Average

variable [IsLocalRing R]
open Polynomial
/-- Existence of an n-th root among the principal units at the
invertible derivative n. The root is obtained in the actual ring by
the monic Henselian lifting property. -/
theorem principal_root
    [HenselianRing R (maximalIdeal R)]
    (n : ℕ) (hn : 0 < n) (hunit : IsUnit (n : R))
    (u : Rˣ) (hu : residue R (u : R) = 1) :
    ∃ a : Rˣ, residue R (a : R) = 1 ∧ a^n = u := by
  let f : R[X] := X^n - C (u : R)
  have monic : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hzero : f.eval 1 ∈ maximalIdeal R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change residue R (f.eval 1) = 0
    simp [f, hu]
  have hderiv : IsUnit ((Ideal.Quotient.mk (maximalIdeal R)) (f.derivative.eval 1)) := by
    have he : f.derivative.eval 1 = (n : R) := by simp [f, Polynomial.derivative_X_pow]
    rw [he]
    exact hunit.map _
  obtain ⟨a, ha, hρ⟩ := HenselianRing.is_henselian f monic 1 hzero hderiv
  have hρ' : residue R a = 1 := by
    have h : residue R (a-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hρ
    rwa [map_sub, map_one, sub_eq_zero] at h
  have hUa : IsUnit a := by
    apply isUnit_of_map_unit (residue R)
    rw [hρ']
    exact isUnit_one
  refine ⟨hUa.unit, ?_, ?_⟩
  · rwa [IsUnit.unit_spec]
  · apply Units.ext
    change ((hUa.unit : R))^n = (u : R)
    rw [IsUnit.unit_spec]
    exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot, f] using ha)


variable {O I G : Type} [Group G] [Fintype I] [DecidableEq I]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsHausdorff (maximalIdeal O) O]

theorem lifted_schur {π : O} (hπ : Irreducible π) (i : I) (ρ : G →* GL I O)
    (scalar : Schur ((GeneralLinearGroup.map (residue O)).comp ρ))
    (C : Matrix I I O) (comm : ∀ g, Commute C (ρ g).val) :
    C = C i i • 1 := by
  have πne := hπ.ne_zero
  have powers : ∀ (r : ℕ) (X : Matrix I I O), X i i = 0 →
      (∀ g, Commute X (ρ g).val) → ∃ Y : Matrix I I O, X = π^r • Y := by
    intro r
    induction r with
    | zero =>
      intro X _ _
      exact ⟨X, by simp⟩
    | succ r ih =>
      intro X hz hcomm
      obtain ⟨b, hb⟩ := scalar ((residue O).mapMatrix X) (fun g => (hcomm g).map (residue O).mapMatrix)
      have hbz : b = 0 := by
        have atDiag := congrArg (fun V : Matrix I I (ResidueField O) => V i i) hb
        change residue O (X i i) = (b • (1 : Matrix I I (ResidueField O))) i i at atDiag
        rw [hz, map_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at atDiag
        exact atDiag.symm
      rw [hbz, zero_smul] at hb
      have divides (a b : I) : π ∣ X a b := by
        have ent := congrArg (fun V : Matrix I I (ResidueField O) => V a b) hb
        change residue O (X a b) = 0 at ent
        have ht := (residue_eq_zero_iff _).mp ent
        rwa [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at ht
      let X' : Matrix I I O := fun a b => (divides a b).choose
      have hX' : X = π • X' := by
        ext a b
        exact (divides a b).choose_spec
      have hz' : X' i i = 0 := by
        have he := congrArg (fun V : Matrix I I O => V i i) hX'
        change X i i = π * X' i i at he
        rw [hz] at he
        exact (mul_eq_zero.mp he.symm).resolve_left πne
      have hc' (g : G) : Commute X' (ρ g).val := by
        have he : π • (X'*(ρ g).val) = π • ((ρ g).val*X') := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hX', (hcomm g).eq]
        ext a b
        apply mul_left_cancel₀ πne
        exact congrArg (fun V : Matrix I I O => V a b) he
      obtain ⟨Y, hY⟩ := ih X' hz' hc'
      exact ⟨Y, by rw [hX', hY, smul_smul, mul_comm, pow_succ]⟩
  let X := C - C i i • 1
  have hx : X i i = 0 := by simp [X, Matrix.sub_apply, Matrix.smul_apply]
  have hc (g : G) : Commute X (ρ g).val := by
    change (C-C i i • 1)*(ρ g).val = (ρ g).val*(C-C i i • 1)
    rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, (comm g).eq]
  have zero : X = 0 := by
    ext a b
    change X a b = 0
    apply (IsHausdorff.eq_iff_smodEq (I:=maximalIdeal O)).mpr
    intro n
    obtain ⟨Y, hn⟩ := powers n X hx hc
    apply SModEq.sub_mem.mpr
    rw [sub_zero,smul_eq_mul,Ideal.mul_top,hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    exact ⟨Y a b, congrArg (fun M : Matrix I I O => M a b) hn⟩
  exact sub_eq_zero.mp zero

end NewProof.Local
