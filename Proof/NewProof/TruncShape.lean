module

public import NewProof.TruncTorus
public import NewProof.TopGenerators

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Inertia shapes. The zero shape accounts for the auxiliary primes
whose variables have disappeared. Marked and extra primes are kept
separate so the witness for each prescribed mark stays identifiable. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Moving


inductive Shape (D ι k : Type) [DecidableEq ι] [Field k] (h : ℕ)
  | zero
  | marked (i : D) (u : Kind ι k)
  | extra (j : ℕ) (hj : 1 ≤ j) (le : j < h) (a : Tag D ι k j) (negative : Bool)

def first (hh : 1 ≤ h) (i : D) : Kind ι k → GL ι (Alg D k h)
  | .inl N => line (var h i) (scalar h) N
  | .inr l => pivot l (oneVar k hh i)

theorem first_val (hh : 1 ≤ h) (i : D) (u : Kind ι k) :
    (first hh i u).val = 1 + tangent h i u := by
  cases u with
  | inl N => rfl
  | inr l => rw [first,pivot_val,var_val,add_sub_cancel_left,tangent_diag]

def extraMatrix (h : ℕ) (a : Tag D ι k j) (negative : Bool) : GL ι (Alg D k h) :=
  let x := line (power k h a.1.val) (scalar h) a.2
  if negative then x⁻¹ else x

namespace Shape
def inertia (hh : 1 ≤ h) : Shape D ι k h → GL ι (Alg D k h)
  | .zero => 1
  | .marked i u => first hh i u
  | .extra _ _ _ a neg => extraMatrix h a neg

def value [DecidableEq D] (m : ℕ) : Shape D ι k h → Vec D m
  | .marked i (.inr _) => axis m i
  | .zero => 1
  | .marked _ (.inl _) => 1
  | .extra _ _ _ _ _ => 1

theorem residual (hh : 1 ≤ h) (u : Shape D ι k h) :
    resGL hh (inertia hh u) = 1 := by
  rw [← MonoidHom.mem_ker,show (resGL (D := D) (ι := ι) (k := k) hh).ker =
    principal (aug D k h) 1 from (principal_eq_ker (residue_ker hh)).symm]
  cases u with
  | zero => exact Subgroup.one_mem _
  | marked i u =>
    rw [mem_principal,inertia,first_val,add_sub_cancel_left]
    exact tangent_deep _ _
  | extra j hj le a neg =>
    have hx := power_mem k h a.1.val
    rw [a.1.property] at hx
    have hm : line (power k h a.1.val) (scalar (D := D) h) a.2 ∈ principal (aug D k h) 1 := by
      rw [mem_principal,line_val,add_sub_cancel_left]
      exact Deep.scalar (Ideal.pow_le_self (by omega) hx) _
    cases neg
    · exact hm
    · exact Subgroup.inv_mem _ hm

theorem determinant [Fact p.Prime] [CharP k p] [Fintype D] [DecidableEq D]
    (hh : 1 ≤ h) (hr : h ≤ p^r) (u : Shape D ι k h) :
    GeneralLinearGroup.det (inertia hh u) = torus D k hh hr (u.value (p^r)) := by
  cases u with
  | zero => rw [inertia,value,map_one,map_one]
  | marked i u =>
    cases u with
    | inl N => rw [inertia,first,line_det,value,map_one]
    | inr l => rw [inertia,first,pivot_det,value,torus_axis]
  | extra _ _ _ _ b =>
    cases b <;> simp [inertia,extraMatrix,value]

theorem period [Fact p.Prime] [CharP k p] (hh : 1 ≤ h) (hr : h ≤ p^r) (hr' : 1 ≤ r)
    (u : Shape D ι k h) : inertia hh u ^ (p^r) = 1 := by
  have hp : (↑(p^r) : Alg D k h) = 0 := by
    let : CharP (Alg D k h) p := char_alg hh
    rw [Nat.cast_pow,CharP.cast_eq_zero,zero_pow (by omega)]
  have hline (x : Alg D k h) (N : ↥(roots ι k)) :
      (line x (scalar h) N)^(p^r) = 1 := by
    rw [line_pow,nsmul_eq_mul,hp,zero_mul,line_zero]
  cases u with
  | zero => rw [inertia,one_pow]
  | marked i u =>
    cases u with
    | inl N => exact hline _ _
    | inr l =>
      have eq (m : ℕ) : (pivot l (oneVar k hh i))^m = pivot l ((oneVar k hh i)^m) := by
        induction m with
        | zero => simp
        | succ n ih => rw [pow_succ,pow_succ,ih,pivot_mul]
      rw [inertia,first,eq,var_pow hh hr,pivot_one]
  | extra _ _ _ a b =>
    cases b <;> simp [inertia,extraMatrix,inv_pow,hline]

#print axioms residual
#print axioms determinant
#print axioms period
end Shape
end NewProof.Trunc
end
