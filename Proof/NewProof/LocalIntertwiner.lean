module

public import NewProof.LocalSchur

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Averaged changes of frame, determinant normalization and the kernel
of the normalized intertwiner extension. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing
variable {Γ ι R : Type} [Group Γ] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n : ℕ} {c : R}

theorem scalar_central (x : Rˣ) (M : GL ι R) :
    Commute (GeneralLinearGroup.scalar ι x) M :=
  Units.ext (Matrix.scalar_commute x.val (fun _ => mul_comm _ _) M.val).eq

theorem scalar_matrix (x : Rˣ) :
    (GeneralLinearGroup.scalar ι x).val = x.val • (1 : Matrix ι ι R) := by
  ext i j
  simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,
    Matrix.one_apply]

theorem scalar_injective (i : ι) :
    Function.Injective (GeneralLinearGroup.scalar ι (R:=R)) := by
  intro x y h
  have he := congrArg (fun U : GL ι R => U.val i i) h
  simp only [scalar_matrix,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at he
  exact Units.ext he

section NormalizedSection
variable [IsLocalRing R]

abbrev reduceUnit (R : Type) [CommRing R] [IsLocalRing R] : Rˣ →* (ResidueField R)ˣ :=
  Units.map (residue R).toMonoidHom

def Normalized (t : (ResidueField R)ˣ →* Rˣ) (A : GL ι R) : Prop :=
  GeneralLinearGroup.det A = t (reduceUnit R (GeneralLinearGroup.det A))

variable {t : (ResidueField R)ˣ →* Rˣ} {X Y : GL ι R}

theorem normalized_one (t : (ResidueField R)ˣ →* Rˣ) : Normalized t (1 : GL ι R) := by
  rw [Normalized,map_one,map_one,map_one]

theorem Normalized.mul (h : Normalized t X) (h' : Normalized t Y) : Normalized t (X*Y) := by
  rw [Normalized,map_mul,map_mul,map_mul]
  exact congrArg₂ (· * ·) h h'

theorem Normalized.inv (h : Normalized t X) : Normalized t X⁻¹ := by
  rw [Normalized,map_inv,map_inv,map_inv]
  exact congrArg Inv.inv h

theorem normalized_teich (ht : ∀ x, residue R (t x).val = x.val)
    {u : (ResidueField R)ˣ} (h : GeneralLinearGroup.det X = t u) : Normalized t X := by
  rw [Normalized,h,show reduceUnit R (t u) = u from Units.ext (ht u)]

theorem normalized_scalar (ht : ∀ x, residue R (t x).val = x.val)
    (x : (ResidueField R)ˣ) : Normalized t (GeneralLinearGroup.scalar ι (t x)) :=
  normalized_teich (u:=x ^ Fintype.card ι) ht (by rw [GeneralLinearGroup.det_scalar,map_pow])

theorem normalize_matrix [HenselianRing R (maximalIdeal R)] (i : ι)
    (hd : IsUnit (Fintype.card ι:R)) (ht : ∀ x, residue R (t x).val = x.val)
    (X : GL ι R) : ∃ a : Rˣ, reduceUnit R a = 1 ∧
      Normalized t (GeneralLinearGroup.scalar ι a * X) := by
  let v := GeneralLinearGroup.det X
  let u := t (reduceUnit R v) * v⁻¹
  have h : reduceUnit R u = 1 := by
    dsimp only [u]
    rw [map_mul,map_inv,show reduceUnit R (t (reduceUnit R v)) = reduceUnit R v from
      Units.ext (ht _),mul_inv_cancel]
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨a,ha,he⟩ := principal_root _ hn hd u (congrArg Units.val h)
  refine ⟨a,Units.ext ha,normalized_teich (u:=reduceUnit R v) ht ?_⟩
  rw [map_mul,GeneralLinearGroup.det_scalar,he]
  exact inv_mul_cancel_right _ _

section Intertwine
variable [Fintype Γ]
theorem lift_intertwiner (hc : c * (Fintype.card Γ:R) = 1)
    (P Q : Γ →* GL ι R) (V : GL ι (ResidueField R))
    (he : ∀ g, GeneralLinearGroup.map (residue R) (Q g) * V =
      V * GeneralLinearGroup.map (residue R) (P g)) :
    ∃ U : GL ι R, GeneralLinearGroup.map (residue R) U = V ∧ ∀ g, Q g * U = U * P g := by
  obtain ⟨Y,hY⟩ := lift_matrix V
  let r := residue R
  let Z := c • intertwiner P Q Y.val
  have hi (g : Γ) : r.mapMatrix ((Q g).val * Y.val * (P g)⁻¹.val) = V.val := by
    rw [← Units.val_mul,← Units.val_mul]
    change (GeneralLinearGroup.map (residue R) (Q g * Y * (P g)⁻¹)).val = _
    rw [map_mul,map_mul,map_inv,hY,he,mul_inv_cancel_right]
  have hz : r.mapMatrix Z = V.val := by
    have hf : r.mapMatrix Z = r c • r.mapMatrix (intertwiner P Q Y.val) :=
      Matrix.ext fun i j => map_mul r c _
    rw [hf,intertwiner,map_sum]
    simp only [hi]
    have hc' := congrArg r hc
    rw [map_mul,map_natCast,map_one] at hc'
    exact average_const hc' V.val
  have hu : IsUnit Z := by
    rw [isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,hz]
    exact (GeneralLinearGroup.det V).ne_zero
  refine ⟨hu.unit,Units.ext hz,fun g => Units.ext ?_⟩
  change (Q g).val * Z = Z * (P g).val
  dsimp only [Z]
  rw [Matrix.mul_smul,Matrix.smul_mul,intertwiner_commutes]

theorem normalized_intertwiner [HenselianRing R (maximalIdeal R)]
    (i : ι) (hc : c * (Fintype.card Γ:R) = 1)
    (hd : IsUnit (Fintype.card ι:R)) (ht : ∀ x, residue R (t x).val = x.val)
    (P Q : Γ →* GL ι R) (V : GL ι (ResidueField R))
    (he : ∀ g, GeneralLinearGroup.map (residue R) (Q g) * V =
      V * GeneralLinearGroup.map (residue R) (P g)) :
    ∃ U : GL ι R, GeneralLinearGroup.map (residue R) U = V ∧ Normalized t U ∧
      ∀ g, Q g * U = U * P g := by
  obtain ⟨U,hU,hu⟩ := lift_intertwiner hc P Q V he
  obtain ⟨a,ha,hN⟩ := normalize_matrix i hd ht U
  refine ⟨GeneralLinearGroup.scalar ι a * U,?_,hN,?_⟩
  · rw [map_mul,GeneralLinearGroup.map_scalar,hU]
    change GeneralLinearGroup.scalar ι (reduceUnit R a) * V = V
    rw [ha,map_one,one_mul]
  · intro g
    rw [← mul_assoc,(scalar_central a (Q g)).symm.eq,mul_assoc,hu,mul_assoc]

end Intertwine
end NormalizedSection

variable [IsDomain R] [IsDiscreteValuationRing R] [IsHausdorff (maximalIdeal R) R]
  {t : (ResidueField R)ˣ →* Rˣ} {X : GL ι R}

/-- A normalized centralizing *unit* is a Teichmüller scalar. The inverse
also centralizes, so the upper-left entry is a unit before reduction. -/
theorem normalized_kernel (i : ι) {π : R} (hπ : Irreducible π)
    (hd : IsUnit (Fintype.card ι:R)) (ht : ∀ x, residue R (t x).val = x.val)
    (P : Γ →* GL ι R) (hs : Schur ((GeneralLinearGroup.map (residue R)).comp P))
    (h : Normalized t X) (hc : ∀ g, Commute X (P g)) :
    ∃ z : (ResidueField R)ˣ, X = GeneralLinearGroup.scalar ι (t z) := by
  have hx : X.val = X.val i i • 1 := lifted_schur hπ i P hs _ fun g => congrArg Units.val (hc g).eq
  have hu : IsUnit (X.val i i) := by
    have he : X.val i i * X⁻¹.val i i = 1 := by
      have hv := congrArg (fun Y : Matrix ι ι R => Y i i) (show X.val * X⁻¹.val = 1 from X.val_inv)
      rw [hx,Matrix.smul_mul,one_mul,Matrix.smul_apply,one_apply_eq] at hv
      exact hv
    exact ⟨⟨_,_,he,(mul_comm _ _).trans he⟩,rfl⟩
  have he : X = GeneralLinearGroup.scalar ι hu.unit := Units.ext <| by
    rw [scalar_matrix,hu.unit_spec]
    exact hx
  rw [he] at h ⊢
  rw [Normalized,GeneralLinearGroup.det_scalar,map_pow,map_pow] at h
  let z := reduceUnit R hu.unit
  refine ⟨z,congrArg (GeneralLinearGroup.scalar ι) ?_⟩
  have hred : reduceUnit R (t z) = z := Units.ext (ht z)
  have hm : reduceUnit R (hu.unit * (t z)⁻¹) = 1 := by
    rw [map_mul,map_inv,hred]; exact mul_inv_cancel _
  apply mul_inv_eq_one.mp
  apply torsion_unique hd (y:=1)
  · exact (congrArg Units.val hm).trans (map_one (residue R)).symm
  · rw [mul_pow,inv_pow,h]; exact mul_inv_cancel _
  · rw [one_pow]

end NewProof.Local
