module

public import NativeActualEliminationWindow

@[expose] public section


noncomputable section

open scoped BigOperators MatrixGroups

namespace LiftingAudit.NativeEliminationWindow

open Matrix RegularFrobenius IntegralWindowAlgebra

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

/-- Equality at width r implies equality after multiplication by pi^A
at width A+r, for actual matrices. -/
theorem scaled_red_congr (π : O) (A r : ℕ) (C D : Matrix I I O)
    (eq : matRed π r C = matRed π r D) :
    matRed π (A+r) (π^A • C) = matRed π (A+r) (π^A • D) := by
  have h : matRed π r (C-D) = 0 := by rw [map_sub, eq, sub_self]
  have hz := scaled_red_zero π A r (C-D) h
  rw [smul_sub, map_sub] at hz
  exact sub_eq_zero.mp hz

/-- A transport congruent to identity at width r has no effect on
a relative matrix at depth A and width r. -/
theorem transport_window_reduction (π : O) (A r : ℕ) (P V : GL I O) (C : Matrix I I O)
    (near : matRed π r P.val = 1)
    (target : matRed π (A+r) V.val = matRed π (A+r) (1+π^A • C)) :
    matRed π (A+r) (P*V*P⁻¹).val = matRed π (A+r) (1+π^A • C) := by
  have h := scaled_red_congr π A r _ _ (stationary_transport π r P C near)
  change matRed π (A+r) (P.val * V.val * (P⁻¹).val) = _
  rw [map_mul, map_mul, target, ← map_mul, ← map_mul, mul_add, add_mul,
    mul_one, Matrix.mul_smul, smul_mul_assoc, Units.mul_inv, map_add, h, ← map_add]

variable [IsLocalRing O]

/-- Perturbing the diagonal at depth 3s preserves exact gap depth s
and supplies new integral unit slopes at all off-diagonal positions. -/
theorem elimination_diagonal_gaps_stationary (π : O) (hπ : π ∈ IsLocalRing.maximalIdeal O)
    {s : ℕ} (hs : 0 < s) (t t' : I → Oˣ) (u : I → I → Oˣ)
    (gap : ∀ a b, a ≠ b → (t a : O) - (t b : O) = π^s * (u a b : O) * (t b : O))
    (near : matRed π (3*s) (diagonalUnit t').val = matRed π (3*s) (diagonalUnit t).val) :
    ∃ u' : I → I → Oˣ, ∀ a b, a ≠ b → (t' a : O) - (t' b : O) = π^s * (u' a b : O) * (t' b : O) := by
  have diff (a : I) : ∃ z : O, (t' a : O) - (t a : O) = π^(3*s)*z := by
    have h := congrArg (fun M : Matrix I I (RingAt O π (3*s)) => M a a) near
    have hr : red π (3*s) ((t' a : O) - (t a : O)) = 0 := by
      rw [map_sub, sub_eq_zero]
      simpa [matRed, Matrix.diagonal, diagonalUnit, RingHom.mapMatrix_apply] using h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
  choose z hz using diff
  let w (a b : I) : O := (u a b : O)*(t b : O) + π^(2*s)*(z a-z b)
  have πzero : IsLocalRing.residue O π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have hw (a b : I) : IsUnit (w a b) := by
    apply isUnit_of_map_unit (IsLocalRing.residue O)
    rw [show w a b = (u a b : O)*(t b : O) + π^(2*s)*(z a-z b) from rfl,
      map_add, map_mul _ (π^(2*s)), map_pow, πzero,
      zero_pow (by omega : 2*s ≠ 0), zero_mul, add_zero, map_mul]
    exact ((u a b).isUnit.map _).mul ((t b).isUnit.map _)
  let u' (a b : I) := (hw a b).unit * (t' b)⁻¹
  refine ⟨u', ?_⟩
  intro a b hab
  have right : (u' a b : O) * (t' b : O) = w a b := by
    change ((hw a b).unit : O) * ↑((t' b)⁻¹) * (t' b : O) = w a b
    rw [mul_assoc, Units.inv_mul, mul_one, IsUnit.unit_spec]
  calc
    _ = ((t a : O) - (t b : O)) + (((t' a : O)-(t a : O))-((t' b : O)-(t b : O))) := by ring
    _ = π^s*(u a b : O)*(t b : O) + (π^(3*s)*z a-π^(3*s)*z b) := by
      rw [gap a b hab, hz a, hz b]
    _ = π^s*w a b := by dsimp [w]; rw [show 3*s = s+2*s by omega, pow_add]; ring
    _ = _ := by rw [mul_assoc, right]

/-- One member of the integral elimination family in its original
frame. The two indicated congruences are literal matrix reductions. -/
structure IntegralEliminationMember (π : O) (s : ℕ) (i j : I) (hij : i ≠ j)
    (Q : ℕ) (tQ : I → Oˣ) where
  P : GL I O
  t : I → Oˣ
  η : O
  pnear : matRed π (2*s) P.val = 1
  dnear : matRed π (3*s) (diagonalUnit t).val = matRed π (3*s) (diagonalUnit tQ).val
  det : GeneralLinearGroup.det (diagonalUnit t) = GeneralLinearGroup.det (diagonalUnit tQ)
  ratio : (t i : O) = (Q : O)*(t j : O)

namespace IntegralEliminationMember

/-- The unramified regular diagonal seed lies in the same family. -/
def seed (π : O) (s : ℕ) (i j : I) (hij : i ≠ j) (Q : ℕ) (tQ : I → Oˣ)
    (ratio : (tQ i : O) = (Q : O)*(tQ j : O)) :
    IntegralEliminationMember π s i j hij Q tQ :=
  ⟨1, tQ, 0, map_one _, rfl, rfl, ratio⟩

variable {π : O} {s : ℕ} {i j : I} {hij : i ≠ j} {Q : ℕ} {tQ : I → Oˣ}
variable (m : IntegralEliminationMember π s i j hij Q tQ)

def frobenius : GL I O := m.P*diagonalUnit m.t*m.P⁻¹

def inertia : GL I O := m.P*rootUnit i j hij (π^(3*s)*m.η)*m.P⁻¹

omit [IsLocalRing O] in
theorem tame : m.frobenius*m.inertia*m.frobenius⁻¹ = m.inertia^Q := by
  have h := congrArg (MulAut.conj m.P) (diagonal_root_relation i j hij m.t (π^(3*s)*m.η) Q m.ratio)
  rw [map_mul, map_mul, map_inv, map_pow] at h
  exact h

/-- The depth-3s integral correction is stationary throughout the
same family in the original frame. Both generator coordinates
of the correction are unchanged under transport. -/
theorem stationary_window (hπ : π ∈ IsLocalRing.maximalIdeal O) {r A : ℕ}
    (hr : 0 < r) (hrs : r ≤ s) (hA : 3*s ≤ A)
    (u : I → I → Oˣ)
    (gap : ∀ k l, k ≠ l → (tQ k : O) - (tQ l : O) = π^s * (u k l : O) * (tQ l : O))
    (C : Matrix I I O) (hC : C.trace = 0)
    (diagonalCondition : (∀ a, C a a = 0) ∨ (C i i = C j j ∧ ∃ k, i ≠ k ∧ j ≠ k))
    (c : O) :
    ∃ m' : IntegralEliminationMember π s i j hij Q tQ,
      GeneralLinearGroup.det m'.frobenius = GeneralLinearGroup.det m.frobenius ∧
      GeneralLinearGroup.det m'.inertia = GeneralLinearGroup.det m.inertia ∧
      matRed π (A+r) (m'.frobenius*m.frobenius⁻¹).val = matRed π (A+r) (1+π^A • C) ∧
      matRed π (A+r) (m'.inertia*m.inertia⁻¹).val =
        matRed π (A+r) (1+π^A • (c • rootMatrix i j)) := by
  obtain ⟨u', hgap⟩ := elimination_diagonal_gaps_stationary π hπ (by omega : 0 < s) tQ m.t u gap m.dnear
  obtain ⟨P, v, a, hv, detv, hP, hV, _, η', hrel, hxdet, hydet, hx, hy⟩ :=
    realize_integral_elimination_window π hπ hr hrs hA i j hij m.t Q m.ratio u' hgap m.η C hC diagonalCondition c
  obtain ⟨η', ha⟩ := η'
  let m' : IntegralEliminationMember π s i j hij Q tQ :=
    { P := m.P*P
      t := v*m.t
      η := η'
      pnear := by change matRed π (2*s) (m.P.val*P.val) = _; rw [map_mul, m.pnear, hP, mul_one]
      dnear := by rw [← diagonalUnit_mul]; change matRed π (3*s) ((diagonalUnit v).val*(diagonalUnit m.t).val) = _; rw [map_mul, hV, one_mul, m.dnear]
      det := by rw [← diagonalUnit_mul, map_mul, detv, one_mul, m.det]
      ratio := by
        change (v i : O)*(m.t i : O) = (Q : O)*((v j : O)*(m.t j : O))
        rw [hv, m.ratio, mul_left_comm] }
  have xf : m'.frobenius = m.P*(P*diagonalUnit (v*m.t)*P⁻¹)*m.P⁻¹ := by
    simp only [m', frobenius, _root_.mul_inv_rev, mul_assoc]
  have yf : m'.inertia = m.P*(P*rootUnit i j hij a*P⁻¹)*m.P⁻¹ := by
    simp only [m', inertia, ha, _root_.mul_inv_rev, mul_assoc]
  have fRel (x y : GL I O) : (m.P*x*m.P⁻¹)*(m.P*y*m.P⁻¹)⁻¹ = m.P*(x*y⁻¹)*m.P⁻¹ := by
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have hrP : matRed π r m.P.val = 1 :=
    matRed_weaken π (by omega : r ≤ 2*s) _ 1 (by simpa only [map_one] using m.pnear) |>.trans (map_one _)
  refine ⟨m', ?_, ?_, ?_, ?_⟩
  · rw [xf, frobenius]
    simpa only [map_mul] using congrArg (fun d => GeneralLinearGroup.det m.P*d*GeneralLinearGroup.det m.P⁻¹) hxdet
  · rw [yf, inertia]
    simpa only [map_mul] using congrArg (fun d => GeneralLinearGroup.det m.P*d*GeneralLinearGroup.det m.P⁻¹) hydet
  · rw [xf, frobenius, fRel]
    exact transport_window_reduction π A r m.P _ C hrP hx
  · rw [yf, inertia, fRel]
    exact transport_window_reduction π A r m.P _ _ hrP hy

end IntegralEliminationMember

#print axioms scaled_red_congr
#print axioms transport_window_reduction
#print axioms elimination_diagonal_gaps_stationary
#print axioms IntegralEliminationMember.tame
#print axioms IntegralEliminationMember.stationary_window

end LiftingAudit.NativeEliminationWindow
