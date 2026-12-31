module

public import NewProof.LocalTangent

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Right translation of integral tangent vectors and stability
under small variations of both the point and the derivative. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R E u β ι : Type} [CommRing R] [NontriviallyNormedField E]
  [Fintype u] [Fintype β] [Fintype ι] [DecidableEq ι]
  {j : R →+* E} {π : R} {D D' : (u → E) →L[E] (Coords β ι → E)} {C : ℝ}

def rightTriv (A : β → GL ι R) : Cochain β ι R ≃ₗ[R] Cochain β ι R where
  toFun z i := z i * (A i)⁻¹.val
  invFun z i := z i * (A i).val
  left_inv z := by
    funext i
    exact (mul_assoc (z i) _ _).trans (by rw [show (A i)⁻¹.val * (A i).val = 1 from (A i).inv_val, mul_one])
  right_inv z := by
    funext i
    exact (mul_assoc (z i) _ _).trans (by rw [show (A i).val * (A i)⁻¹.val = 1 from (A i).val_inv, mul_one])
  map_add' z w := funext fun i => add_mul (z i) (w i) _
  map_smul' a z := funext fun i => Matrix.smul_mul a (z i) _

def relative (j : R →+* E) (A : β → GL ι R) (D : (u → E) →L[E] (Coords β ι → E)) :=
  (tangent j D).map (rightTriv A).toLinearMap

variable {A A' : β → GL ι R}

omit [Fintype u] [Fintype β] in
theorem mem_relative {z : Cochain β ι R} :
    z ∈ relative j A D ↔ ∃ v, D v = entriesOf j ((rightTriv A).symm z) := by
  change _ ↔ (rightTriv A).symm z ∈ tangent j D
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ((rightTriv A).symm_apply_apply w).symm ▸ hw
  · intro h
    exact ⟨_,h,(rightTriv A).apply_symm_apply z⟩

theorem relative_dim [IsDomain R] [IsDiscreteValuationRing R] (h : IntegralBall j π)
    (hc : 0 < C) (hb : ∀ x, ‖x‖ ≤ C * ‖D x‖) :
    Module.finrank R (relative j A D) = Fintype.card u :=
  ((rightTriv A).submoduleMap (tangent j D)).finrank_eq.symm.trans (tangent_dim h hc hb)

omit [Fintype u] [Fintype β] in
theorem relative_sat (h : IntegralBall j π) {z : Cochain β ι R}
    (hz : π • z ∈ relative j A D) : z ∈ relative j A D := by
  rw [mem_relative] at hz ⊢
  rw [map_smul] at hz
  exact tangent_sat h hz

def Conjugations (j : R →+* E) (A : β → GL ι R) (D : (u → E) →L[E] (Coords β ι → E)) : Prop :=
  ∀ B : Matrix ι ι R, ∃ v, D v = entriesOf j (fun i => B * (A i).val - (A i).val * B)

omit [Fintype u] [Fintype β] in
theorem relative_cobound {G : Type} [Group G] {σ : G →* GL ι R} {gen : β → G}
    (h : Conjugations j (σ ∘ gen) D) (B : Matrix ι ι R) :
    matrixCobound σ B ∘ gen ∈ relative j (σ ∘ gen) D := by
  apply mem_relative.mpr
  obtain ⟨v,hv⟩ := h B
  refine ⟨v,hv.trans (congrArg (entriesOf j) (funext fun i => ?_))⟩
  change B * (σ (gen i)).val - (σ (gen i)).val * B =
    (B - (σ (gen i)).val * B * (σ (gen i))⁻¹.val) * (σ (gen i)).val
  rw [sub_mul, mul_assoc _ (σ (gen i))⁻¹.val,
    show (σ (gen i))⁻¹.val * (σ (gen i)).val = 1 from (σ (gen i)).inv_val, mul_one]

variable {r : ℕ}

theorem values_congr (h : IntegralBall j π)
    (hc : ‖entriesOf j (fun i => (A i).val) - entriesOf j (fun i => (A' i).val)‖ ≤ ‖j π‖^r)
    (i : β) : GeneralLinearGroup.map (principalAdicMk π r) (A i) =
      GeneralLinearGroup.map (principalAdicMk π r) (A' i) :=
  Units.ext (congrFun (h.entries_congr hc) i)

omit [Fintype β] in
theorem rightTriv_congr
    (hc : ∀ i, GeneralLinearGroup.map (principalAdicMk π r) (A i) =
      GeneralLinearGroup.map (principalAdicMk π r) (A' i))
    {z z' : Cochain β ι R} (hz : modCochain π r z = modCochain π r z') :
    modCochain π r (rightTriv A z) = modCochain π r (rightTriv A' z') := by
  funext i
  have he : (principalAdicMk π r).mapMatrix (A i)⁻¹.val =
      (principalAdicMk π r).mapMatrix (A' i)⁻¹.val :=
    congrArg (fun g => g⁻¹.val) (hc i)
  exact (map_mul (principalAdicMk π r).mapMatrix (z i) _).trans
    ((congrArg₂ (· * ·) (congrFun hz i) he).trans (map_mul _ _ _).symm)

variable [IsUltrametricDist E]

theorem pi_ultra {α : Type} [Fintype α] (x y : α → E) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i =>
    (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
      (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))

theorem tangent_match (h : IntegralBall j π) (hc : 0 < C)
    (hb : ∀ x, ‖x‖ ≤ C * ‖D x‖) (hd : ‖D-D'‖ * C ≤ ‖j π‖^r)
    {z : Cochain β ι R} (hz : z ∈ tangent j D) :
    ∃ z' ∈ tangent j D', modCochain π r z' = modCochain π r z := by
  obtain ⟨v,hv⟩ := hz
  have hvc : ‖v‖ ≤ C := (hb v).trans (by
    rw [hv]
    exact mul_le_of_le_one_right hc.le (h.entries_norm z))
  have he : ‖D' v - entriesOf j z‖ ≤ ‖j π‖^r := by
    rw [← hv, norm_sub_rev]
    exact ((D-D').le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hvc (norm_nonneg _)).trans hd)
  have hn : ‖D' v‖ ≤ 1 := by
    have hx := pi_ultra (D' v - entriesOf j z) (entriesOf j z)
    rw [sub_add_cancel] at hx
    exact hx.trans (max_le (he.trans (pow_le_one₀ (norm_nonneg _) h.small.le)) (h.entries_norm _))
  obtain ⟨z',hz'⟩ := h.entries_of_norm hn
  exact ⟨z',⟨v,hz'.symm⟩,h.entries_congr (by rw [hz']; exact he)⟩

theorem relative_subset (h : IntegralBall j π) (hc : 0 < C)
    (hb : ∀ x, ‖x‖ ≤ C * ‖D x‖) (hd : ‖D-D'‖ * C ≤ ‖j π‖^r)
    (ha : ∀ i, GeneralLinearGroup.map (principalAdicMk π r) (A i) =
      GeneralLinearGroup.map (principalAdicMk π r) (A' i)) :
    modCochain π r '' (relative j A D : Set (Cochain β ι R)) ⊆
      modCochain π r '' (relative j A' D' : Set (Cochain β ι R)) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨z',hz',he⟩ := tangent_match h hc hb hd hz
  exact ⟨_,⟨_,hz',rfl⟩,rightTriv_congr (fun i => (ha i).symm) he⟩

theorem relative_eq (h : IntegralBall j π) (hc : 0 < C)
    (hb : ∀ x, ‖x‖ ≤ C * ‖D x‖) (hb' : ∀ x, ‖x‖ ≤ C * ‖D' x‖)
    (hd : ‖D-D'‖ * C ≤ ‖j π‖^r)
    (ha : ∀ i, GeneralLinearGroup.map (principalAdicMk π r) (A i) =
      GeneralLinearGroup.map (principalAdicMk π r) (A' i)) :
    modCochain π r '' (relative j A D : Set (Cochain β ι R)) =
      modCochain π r '' (relative j A' D' : Set (Cochain β ι R)) :=
  Set.Subset.antisymm (relative_subset h hc hb hd ha)
    (relative_subset h hc hb' (by rw [norm_sub_rev]; exact hd) (fun i => (ha i).symm))

end NewProof.Local
