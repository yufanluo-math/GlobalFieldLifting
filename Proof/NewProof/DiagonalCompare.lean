module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.DiagonalRecorder

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Common quotient of the model and the marked subgroup

The first coordinate keeps the required matrix precision. The second
coordinate keeps the full determinant character. Equality of ranges is
proved in both directions without choosing lifts compatibly.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded PowerSeries IsLocalRing
open scoped PowerSeries.WithPiTopology

variable {n G k R T Δ : Type*} [Fintype n] [DecidableEq n]
  [Field k] [CommRing R] [CommRing T] [Group G] [CommGroup Δ]
  [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace T] [DiscreteTopology T]
  [TopologicalSpace Δ] [DiscreteTopology Δ]

omit [DiscreteTopology T] in
theorem continuous_reduction {A : Type*} [CommRing A] [TopologicalSpace A]
    {q : A →+* T} (hq : Continuous q) :
    Continuous (GeneralLinearGroup.map (n := n) q) := by
  have hm : Continuous (q.mapMatrix : Matrix n n A →+* Matrix n n T) := by
    apply continuous_matrix
    intro i j
    exact hq.comp ((continuous_apply j).comp (continuous_apply i))
  exact Units.continuous_map (f := (q.mapMatrix : Matrix n n A →+* Matrix n n T).toMonoidHom) hm

theorem ambient_record {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (i₀ : n) (e : model k i₀ →* Q) (he : Continuous e) (B : Subgroup Q)
    (hs : ∀ x : model k i₀, x.val ∈ principalSL X → e x ∈ B)
    (hm : ∀ x : model k i₀, x.val = marker i₀ (principalUnit k) → e x ∈ B) :
    e.range ≤ B := by
  let H := model k i₀
  let C := B.comap e
  let D := C.map H.subtype
  have hC : IsClosed (C : Set H) := (isClosed_discrete (B : Set Q)).preimage he
  have hD : IsClosed (D : Set (GL n k⟦X⟧)) := by
    rw [show D = C.map H.subtype from rfl, Subgroup.coe_map]
    exact (ambient_closed X i₀ (principalUnit k)).isClosedEmbedding_subtypeVal.isClosedMap _ hC
  have h : H ≤ D := by
    apply Subgroup.topologicalClosure_minimal _ _ hD
    refine sup_le (fun x hx => ?_) (Subgroup.zpowers_le.mpr ?_)
    · exact ⟨⟨x,ambient_le _ _ _ hx⟩,hs _ hx,rfl⟩
    · exact ⟨⟨_,marker_mem principalUnit_val i₀ i₀⟩,hm _ rfl,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,heq⟩ := h x.prop
  exact (Subtype.ext heq : y = x) ▸ hy

variable [IsLocalRing R] {P : G →* GL n R} {δ : G →* Δ} {π : R} {u : Rˣ} {z : Δ}
    {p : ℕ} [Fact p.Prime] [CharP k p]

theorem MarkedImage.compare (h : MarkedImage P δ π u z) (i₀ : n)
    (hπ : π ∈ maximalIdeal R) {r : ℕ} (hz : z^(p^r) = 1)
    (q : R →+* T) (hq : Function.Surjective q) (hkq : RingHom.ker q ≤ Ideal.span {π})
    (s : k⟦X⟧ →+* T) (hs : Function.Surjective s) (hks : RingHom.ker s ≤ Ideal.span {X})
    (hc : Continuous s) (he : s X = q π) :
    ∃ e : model k i₀ →* GL n T × Δ, Continuous e ∧ e.range = (record P δ q).range ∧
      (∀ x : model k i₀, (e x).1 = GeneralLinearGroup.map s x.val) ∧
      (∀ (i : n) (x : model k i₀) (y : G), x.val = marker i (principalUnit k) →
        P y = marker i u → δ y = z → e x = record P δ q y) := by
  obtain ⟨d,hd,hd₁,hd₂⟩ := determinant_recorder (k := k) i₀ hz
  let H := model k i₀
  let e := record H.subtype d s
  let a := record P δ q
  have ce : Continuous e :=
    ((continuous_reduction hc).comp continuous_subtype_val).prodMk hd
  have marks (i : n) (x : H) (y : G) (hx : x.val = marker i (principalUnit k))
      (hy : P y = marker i u) (hy' : δ y = z) : e x = a y := by
    apply Prod.ext
    · change GeneralLinearGroup.map s x.val = GeneralLinearGroup.map q (P y)
      rw [hx,hy]
      exact marker_compatible i (by rw [principalUnit_val, h.unit, map_add, map_add,
        map_one, map_one, he])
    · exact (hd₂ i x hx).trans hy'.symm
  refine ⟨e, ce, le_antisymm ?_ ?_, fun _ => rfl, marks⟩
  · apply ambient_record i₀ e ce
    · intro x hx
      have hh := map_principalSL (q := s) hx
      rw [he, ← reduce_special i₀ hπ hq hkq] at hh
      obtain ⟨D,hD,hDx⟩ := hh
      obtain ⟨y,hy,hy'⟩ := h.special D hD
      refine ⟨y, Prod.ext ?_ (hy'.trans (hd₁ x hx).symm)⟩
      change GeneralLinearGroup.map q (P y) = _
      rw [hy]
      exact hDx
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := h.marks i₀
      exact ⟨y, (marks i₀ x y hx hy hy').symm⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨y₀,hy₀,hy₀'⟩ := h.marks i₀
  have hym : a y₀ ∈ e.range :=
    ⟨⟨_,marker_mem principalUnit_val i₀ i₀⟩,marks i₀ _ y₀ rfl hy₀ hy₀'⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (h.cyclic y)
  let g := y * (y₀^m)⁻¹
  have hg : δ g = 1 := by simp [g, hy₀', hm]
  have hg' : P g ∈ principalSL π := ⟨h.principal g, h.det_one g hg⟩
  have hh := map_principalSL (q := q) hg'
  rw [← he, ← reduce_special i₀ series_maximal hs hks] at hh
  obtain ⟨D,hD,hDg⟩ := hh
  let x : H := ⟨D,ambient_le _ _ _ hD⟩
  have hgm : a g ∈ e.range := ⟨x,Prod.ext hDg ((hd₁ x hD).trans hg.symm)⟩
  have hm' := e.range.mul_mem hgm (e.range.zpow_mem hym m)
  rw [← map_zpow, ← map_mul, show g * y₀^m = y by unfold g; group] at hm'
  exact hm'

#print axioms MarkedImage.compare
end NewProof.Diagonal
