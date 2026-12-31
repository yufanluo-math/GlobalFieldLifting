module

public import NewProof.AuxTameStep

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A simultaneous correction of the two generator matrices
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix LiftingAudit IsLocalRing
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    {π y : R} {a r l s : ℕ} {i j : I} {h : i ≠ j} {x u : I → Rˣ}
local notation "M" => Matrix I I R

theorem scalar_near {v z : R}
    (he : principalAdicMk π (a+r) v = principalAdicMk π (a+r) (1 + π^a * z)) :
    principalAdicMk π a v = 1 := by
  have eq : principalAdicMk π a v = principalAdicMk π a (1 + π^a * z) :=
    congrArg (principalAdicReduce π (show a ≤ a+r by omega)) he
  rw [eq,map_add,map_one,map_mul,scalar_zero.mpr (dvd_refl _),zero_mul,add_zero]

theorem diag_relative {A : M}
    (he : ∀ k, principalAdicMk π (a+r) (u k) =
      principalAdicMk π (a+r) (1 + π^a * A k k)) :
    red π a (X u) = 1 ∧
      readM π (a+r) (X u).val = readM π (a+r) (1 + π^a • diagonal (fun k => A k k)) := by
  constructor
  · apply GeneralLinearGroup.ext
    intro b c
    change principalAdicMk π a (diagonal (fun k => (u k : R)) b c) =
      (1 : Matrix I I _) b c
    by_cases hbc : b = c
    · subst c
      rw [diagonal_apply_eq,one_apply_eq]
      exact scalar_near (he b)
    · rw [diagonal_apply_ne _ hbc,one_apply_ne hbc,map_zero]
  · ext b c
    change principalAdicMk π (a+r) (diagonal (fun k => (u k : R)) b c) =
      principalAdicMk π (a+r) ((1 + π^a • diagonal (fun k => A k k) : M) b c)
    rw [Matrix.add_apply,Matrix.smul_apply]
    by_cases hbc : b = c
    · subst c
      rw [diagonal_apply_eq,one_apply_eq,diagonal_apply_eq]
      exact he b
    · rw [diagonal_apply_ne _ hbc,one_apply_ne hbc,diagonal_apply_ne _ hbc,smul_zero,zero_add]

theorem root_relative (h : i ≠ j) (y b π : R) (l : ℕ) :
    red π l (Y h (y + π^l*b)) = red π l (Y h y) ∧
    (Y h (y + π^l*b)).val * (Y h y)⁻¹.val = 1 + π^l • (b • N i j) := by
  rw [add_comm y,← Y_mul]
  have he : red π l (Y h (π^l*b)) = 1 := by
    apply Units.ext
    change (principalAdicMk π l).mapMatrix (Y h (π^l*b)).val = 1
    rw [Y_val,map_add,map_one,map_smul_matrix,map_mul,scalar_zero.mpr (dvd_refl _),
      zero_mul,zero_smul,add_zero]
  rw [map_mul,he,one_mul,Units.val_mul,mul_assoc,Units.mul_inv,mul_one,Y_val,smul_smul]
  exact ⟨rfl,rfl⟩

theorem full_cob {A U : M} (hr : ∀ b c, b ≠ c → cob (X x) U b c = π^s * A b c) :
    cob (X x) U + π^s • diagonal (fun k => A k k) = π^s • A := by
  ext b c
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  by_cases hbc : b = c
  · subst c
    rw [cob_X_diag,diagonal_apply_eq,zero_add]
  · rw [hr b c hbc,diagonal_apply_ne _ hbc,smul_zero,add_zero,smul_eq_mul]

theorem motion [IsLocalRing R] (hπ : π ∈ maximalIdeal R)
    (hl : 0 < l) (ha : l+s = a) (hr : a+r ≤ l+l)
    {z : Bool → M} (hz : z ∈ tangent (π^s) x h y) :
    ∃ (P : GL I R) (u : I → Rˣ) (y' : R),
      red π l P = 1 ∧ (∏ k, u k) = 1 ∧ u i = u j ∧
      red π l (X (u*x)) = red π l (X x) ∧ red π l (Y h y') = red π l (Y h y) ∧
      readM π (a+r) ((P * X (u*x) * P⁻¹).val * (X x)⁻¹.val) =
        readM π (a+r) (1 + π^a • z false) ∧
      readM π (a+r) ((P * Y h y' * P⁻¹).val * (Y h y)⁻¹.val) =
        readM π (a+r) (1 + π^a • z true) := by
  obtain ⟨ht,ha',U,b,hU,hb⟩ := hz
  obtain ⟨P,hP,hPred⟩ := perturb_unit hπ hl U
  obtain ⟨u,hu,hij,he⟩ := diagonal_direction hπ h (by omega : 0 < a) (by omega : r ≤ a) ht ha'
  obtain ⟨hu0,hux⟩ := diag_relative he
  obtain ⟨hy0,hy⟩ := root_relative h y b π l
  refine ⟨P,u,y+π^l*b,hPred,hu,hij,?_,hy0,?_,?_⟩
  · rw [X_mul,map_mul,red_one_weaken (by omega : l ≤ a) hu0,one_mul]
  · apply conjugate_step (B := π^s • diagonal (fun k => z false k k)) hP hr
    · rw [X_mul,Units.val_mul,mul_assoc,Units.mul_inv,mul_one,smul_smul,← pow_add,ha]
      exact hux
    · rw [full_cob hU,smul_smul,← pow_add,ha]
  · apply conjugate_step (B := b • N i j) hP hr
    · rw [hy]
    · rw [← hb,smul_smul,← pow_add,ha]

#print axioms motion
end NewProof.AuxTame
