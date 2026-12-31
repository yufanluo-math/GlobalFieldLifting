module

public import MarkedRootCentralizerLift433
public import DVRTruncatedNativeResidue433

@[expose] public section


/-! Integral changes of frame and the original three cases of the
centralizer lifting statement. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {O R I : Type*} [CommRing O] [CommRing R] [Fintype I] [DecidableEq I]

def frame (P : GL I O) : Matrix I I O ≃+* Matrix I I O where
  toFun A := P.val*A*(P⁻¹).val
  invFun A := (P⁻¹).val*A*P.val
  left_inv A := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]
  map_mul' A B := by simp [mul_assoc]
  map_add' A B := by simp [mul_add,add_mul]

theorem frame_inverse (P : GL I O) (A : Matrix I I O) : frame P⁻¹ (frame P A)=A :=
  (frame P).left_inv A
theorem frame_apply_inverse (P : GL I O) (A : Matrix I I O) : frame P (frame P⁻¹ A)=A :=
  (frame P).right_inv A
theorem frame_smul (P : GL I O) (s : O) (A : Matrix I I O) :
    frame P (s • A)= s • frame P A := by
  change (P.val*(s • A))*(P⁻¹).val=_
  rw [mul_smul_comm,smul_mul_assoc]
  rfl
theorem frame_trace (P : GL I O) (A : Matrix I I O) : (frame P A).trace=A.trace := Matrix.trace_units_conj P A
theorem map_frame (f : O →+* R) (P : GL I O) (A : Matrix I I O) :
    f.mapMatrix (frame P A)=frame (GeneralLinearGroup.map f P) (f.mapMatrix A) := by
  change f.mapMatrix (P.val*A*(P⁻¹).val)=_
  rw [map_mul,map_mul]
  rfl

theorem frame_exp (π : O) (d l : ℕ) (hl : l≤d) (P : GL I O)
    (C : Matrix I I (PrincipalAdicQuotient π l)) :
    let Pm := GeneralLinearGroup.map (principalAdicMk π (d+l)) P
    Pm*principalMatrixExp π d l hl (Multiplicative.ofAdd C)*Pm⁻¹=
      principalMatrixExp π d l hl (Multiplicative.ofAdd (frame (GeneralLinearGroup.map (principalAdicMk π l) P) C)) := by
  intro Pm
  rw [principalMatrixExp_conjugation π d l hl,mul_assoc,mul_inv_cancel,mul_one]
  rfl

variable [IsDomain O] [IsDiscreteValuationRing O] {k : Type*} [Field k]
theorem two_unit (π : O) (hπ : Irreducible π) (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : PrincipalAdicQuotient π 1 ≃+* k) (hp : p≠2) : IsUnit (2:O) := by
  apply isUnit_of_map_unit (IsLocalRing.residue O)
  apply isUnit_iff_ne_zero.mpr
  intro h
  have H : (2:k)=0 := by
    let r := (principalAdicResidueEquiv433 π hπ).symm.trans e
    simpa only [map_ofNat,map_zero] using congrArg r (show (2:IsLocalRing.ResidueField O)=0 by simpa only [map_ofNat] using h)
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp ((CharP.cast_eq_zero_iff k p 2).mp H))

/-- Every width, every integral conjugate, and exactly the dyadic rank-two
restriction. The same integral lift satisfies the additional root-line conclusion. -/
theorem integral_lift (π : O) (hπ : Irreducible π) (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : PrincipalAdicQuotient π 1 ≃+* k) (d l : ℕ) (hl : l≤d) (hpos : 0<l)
    (i j : I) (hij : i≠j) (P : GL I O) (N : Matrix I I O) (hN : N=frame P (root O i j))
    (C : Matrix I I (PrincipalAdicQuotient π l)) (htr : C.trace=0)
    (hcom : Commute C ((principalAdicMk π l).mapMatrix N))
    (hline : p=2 → Fintype.card I=2 → ∃ c : PrincipalAdicQuotient π l, C=c • (principalAdicMk π l).mapMatrix N) :
    ∃ Z : GL I O, GeneralLinearGroup.det Z=1 ∧ Commute Z.val N ∧
      GeneralLinearGroup.map (principalAdicMk π (d+l)) Z=principalMatrixExp π d l hl (Multiplicative.ofAdd C) ∧
      (p=2 → Fintype.card I=2 → ∃ b : O, Z.val=1+(π^d*b) • N) := by
  classical
  subst N
  let q := principalAdicMk π l
  let P₀ := GeneralLinearGroup.map q P
  let C₀ := frame P₀⁻¹ C
  have hC : frame P₀ C₀=C := frame_apply_inverse P₀ C
  have hN₀ : q.mapMatrix (frame P (root O i j))=frame P₀ (root _ i j) := by rw [map_frame,map_root]
  have hcom₀ : Commute C₀ (root _ i j) := by
    apply (frame P₀).injective
    rw [map_mul,map_mul,hC,←hN₀]
    exact hcom.eq
  have htr₀ : C₀.trace=0 := (frame_trace P₀⁻¹ C).trans htr
  have chooseZ : ∃ Z : GL I O, GeneralLinearGroup.det Z=1 ∧ Commute Z.val (root O i j) ∧
      GeneralLinearGroup.map (principalAdicMk π (d+l)) Z=principalMatrixExp π d l hl (Multiplicative.ofAdd C₀) ∧
      (p=2 → Fintype.card I=2 → ∃ b : O, Z.val=1+(π^d*b) • root O i j) := by
    by_cases hep : p=2 ∧ Fintype.card I=2
    · obtain ⟨c,hc⟩ := hline hep.1 hep.2
      have hc' : C₀=c • root _ i j := by
        apply (frame P₀).injective
        rw [hC,frame_smul,←hN₀]
        exact hc
      obtain ⟨Z,b,hd,hz,hb,he⟩ := line_lift π d l hl i j hij c
      exact ⟨Z,hd,hz,hc' ▸ he,fun _ _ => ⟨b,hb⟩⟩
    · have vac {Z : GL I O} : p=2 → Fintype.card I=2 → ∃ b : O, Z.val=1+(π^d*b) • root O i j :=
        fun hp hI => (hep ⟨hp,hI⟩).elim
      by_cases ht : ∃ a : I, i≠a ∧ j≠a
      · obtain ⟨a,hia,hja⟩ := ht
        have hm : π∈IsLocalRing.maximalIdeal O := by rw [hπ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _
        obtain ⟨Z,hd,hz,he⟩ := isolated_lift π hm d l hl (lt_of_lt_of_le hpos hl) i j a hij hia hja C₀ htr₀ hcom₀
        exact ⟨Z,hd,hz,he,vac⟩
      · have hall (a : I) : a=i ∨ a=j := by by_contra! hn; exact ht ⟨a,hn.1.symm,hn.2.symm⟩
        have huniv : (Finset.univ : Finset I)={i,j} := by ext a; simpa only [Finset.mem_univ,
          true_iff,Finset.mem_insert,Finset.mem_singleton] using hall a
        have hI : Fintype.card I=2 := by rw [←Finset.card_univ,huniv]; simp [hij]
        have h2 : IsUnit (2 : PrincipalAdicQuotient π l) := by
          simpa only [map_ofNat] using (two_unit π hπ p e (fun hp => hep ⟨hp,hI⟩)).map q
        have hc := two_coordinate_line i j hij hall h2 C₀ htr₀ hcom₀
        obtain ⟨Z,_,hd,hz,_,he⟩ := line_lift π d l hl i j hij (C₀ i j)
        exact ⟨Z,hd,hz,hc ▸ he,vac⟩
  obtain ⟨Z,hd,hz,he,hb⟩ := chooseZ
  refine ⟨P*Z*P⁻¹,?_,?_,?_,?_⟩
  · simp only [map_mul,map_inv,hd,mul_one,mul_inv_cancel]
  · change Commute (frame P Z.val) (frame P _)
    exact hz.map (frame P)
  · rw [map_mul,map_mul,map_inv,he,frame_exp]
    exact congrArg (fun D => principalMatrixExp π d l hl (Multiplicative.ofAdd D)) hC
  · intro hp hI
    obtain ⟨b,hb⟩ := hb hp hI
    refine ⟨b,?_⟩
    change frame P Z.val=_
    rw [hb,map_add,map_one,frame_smul]

#print axioms frame_exp
#print axioms two_unit
#print axioms integral_lift
end LiftingAudit.MarkedRoot
