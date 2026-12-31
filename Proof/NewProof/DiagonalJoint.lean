module

public import NewProof.DiagonalDepth
public import NewProof.DiagonalGenerators
public import NewProof.GradedQuotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The finite joint image

Here the abelian coordinate includes the entire determinant and the
cyclotomic coordinate. Elements of the marked subgroup are represented
by their matrix and this coordinate, with the latter allowed to have
larger order than the reduced matrix determinant.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded IsLocalRing
open scoped commutatorElement

variable {n G R S T Δ : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [CommRing T] [Group G] [CommGroup Δ]
    {P : G →* GL n R} {δ : G →* Δ} {π : R} {u : Rˣ} {z : Δ}

/-- Matrix and auxiliary-coordinate description of the marked subgroup. -/
structure MarkedImage (P : G →* GL n R) (δ : G →* Δ) (π : R) (u : Rˣ) (z : Δ) : Prop where
  separate : ∀ g h, P g = P h → δ g = δ h → g = h
  principal : ∀ g, P g ∈ Graded.principal (Ideal.span {π}) 1
  cyclic : ∀ g, δ g ∈ Subgroup.zpowers z
  det_one : ∀ g, δ g = 1 → GeneralLinearGroup.det (P g) = 1
  special : ∀ A ∈ principalSL π, ∃ g, P g = A ∧ δ g = 1
  unit : u.val = 1+π
  marks : ∀ i, ∃ y, P y = marker i u ∧ δ y = z

def depthGroup (P : G →* GL n R) (δ : G →* Δ) (π : R) (l : ℕ) : Subgroup G :=
  (Graded.principal (Ideal.span {π}) l).comap P ⊓ δ.ker

def record (P : G →* GL n R) (δ : G →* Δ) (q : R →+* T) : G →* GL n T × Δ :=
  ((GeneralLinearGroup.map q).comp P).prod δ

theorem depth_map {I : Ideal R} {D : Ideal S} {l : ℕ} {A : GL n R}
    {q : R →+* S} (hq : I.map q ≤ D) (hA : A ∈ principal I l) :
    GeneralLinearGroup.map q A ∈ principal D l := by
  apply mem_principal.mpr
  have he : (GeneralLinearGroup.map q A).val - 1 = (A.val-1).map q := by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_one _ (map_zero q) (map_one q)]
    rfl
  rw [he]
  intro i j
  apply Ideal.pow_right_mono hq
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem q (mem_principal.mp hA i j)

theorem record_kernel (q : R →+* T) {l : ℕ} (hq : RingHom.ker q = (Ideal.span {π})^l)
    {g : G} (hg : record P δ q g = 1) : g ∈ depthGroup P δ π l := by
  refine ⟨?_, congrArg Prod.snd hg⟩
  change P g ∈ principal _ _
  apply mem_principal.mpr
  have h := congrArg (fun a : GL n T × Δ => a.1.val) hg
  change q.mapMatrix (P g).val = 1 at h
  intro i j
  rw [← hq]
  have he : q.mapMatrix ((P g).val - 1) = 0 := by rw [map_sub, map_one, h, sub_self]
  exact congrArg (fun M => M i j) he

namespace MarkedImage

theorem depth_image (h : MarkedImage P δ π u z) (l : ℕ) (hl : 1 ≤ l) :
    (depthGroup P δ π l).map P = gamma (Ideal.span {π}) l := by
  apply le_antisymm
  · rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
    exact ⟨hg, h.det_one g he⟩
  · intro A hA
    obtain ⟨g, hg, hd⟩ := h.special A (gamma_anti hl hA)
    exact ⟨g, ⟨show P g ∈ Graded.principal _ _ by rw [hg]; exact hA.1, hd⟩, hg⟩

theorem commutator_depth [IsLocalRing R] (h : MarkedImage P δ π u z)
    (i₀ : n) (hπ : π ∈ maximalIdeal R) (hn : IsNilpotent (Ideal.span {π}))
    (l : ℕ) (hl : 1 ≤ l) :
    depthGroup P δ π (l+1) ≤ ⁅(⊤ : Subgroup G), depthGroup P δ π l⁆ := by
  let I := Ideal.span {π}
  let B := (⊤ : Subgroup G).map P
  have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hπ
  have hB : B ≤ Graded.principal I 1 := by rintro _ ⟨g,_,rfl⟩; exact h.principal g
  have hc : Covers I 1 B := (gamma_covers i₀ hI le_rfl).mono (by
    rw [← h.depth_image 1 le_rfl]
    exact Subgroup.map_mono le_top)
  have hm : Diagonals I 1 B := marker_terms h.unit (fun i => by
    obtain ⟨y, hy, _⟩ := h.marks i
    exact ⟨y, Subgroup.mem_top y, hy⟩)
  have he : ⁅(⊤ : Subgroup G), depthGroup P δ π l⁆.map P = gamma I (l+1) := by
    rw [Subgroup.map_commutator, h.depth_image l hl, Nat.add_comm l 1]
    exact comm_nilpotent i₀ hI hn le_rfl hl hB hc hm
  have hδ : ⁅(⊤ : Subgroup G), depthGroup P δ π l⁆ ≤ δ.ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    change δ ⁅a,b⁆ = 1
    simp [commutatorElement_def, mul_assoc]
  intro g hg
  have hp : P g ∈ gamma I (l+1) := ⟨hg.1,h.det_one g hg.2⟩
  rw [← he] at hp
  obtain ⟨y, hy, heq⟩ := hp
  exact (h.separate y g heq ((show δ y = 1 from hδ hy).trans (show δ g = 1 from hg.2).symm)) ▸ hy

theorem record_vanish [IsLocalRing R] (h : MarkedImage P δ π u z)
    (i₀ : n) (hπ : π ∈ maximalIdeal R) (hn : IsNilpotent (Ideal.span {π}))
    {w : ℕ} {D : Ideal S} (hw : D^w = ⊥)
    (q : R →+* T) (hq : RingHom.ker q = (Ideal.span {π})^(w+1))
    (r : R →+* S) (hr : (Ideal.span {π}).map r ≤ D)
    {f : G → Matrix n n S} (hf : Crossed ((GeneralLinearGroup.map r).comp P) f) :
    ∀ g, record P δ q g = 1 → Congr (f g) 0 := by
  intro g hg
  exact kills_last hf (depthGroup P δ π)
    (fun x => depth_map hr (h.principal x)) (fun _ _ _ hy => depth_map hr hy.1)
    (h.commutator_depth i₀ hπ hn) hw g (record_kernel q hq hg)

end MarkedImage

#print axioms MarkedImage.record_vanish
end NewProof.Diagonal
