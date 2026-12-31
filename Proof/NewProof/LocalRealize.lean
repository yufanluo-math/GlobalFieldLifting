module

public import NewProof.LocalGeneratorLattice

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Passage from the analytic estimates on generator matrices to
a family with the stated fixed congruence precision, depth and rank. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι β : Type} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι]
  {π : R} {w d t : ℕ} {gen : β → G} {σ₀ : G →* GL ι R}

omit [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Corrects.congr {a r : ℕ} (hr : r ≤ a) {z y : Cochain G ι R}
    {σ τ : G →* GL ι R} (hc : Corrects π a r z σ τ)
    (he : modCochain π r z = modCochain π r y) : Corrects π a r y σ τ := by
  intro g
  apply (correctionRatio_eq_exp hr (y g) g).mp
  have h := (correctionRatio_eq_exp (σ := σ) (τ := τ) (π := π) hr (z g) g).mpr (hc g)
  exact h.trans (congrArg (fun X => principalMatrixExp π a r hr (Multiplicative.ofAdd X)) (congrFun he g))

namespace GeneratorFamily
variable (F : GeneratorFamily π w d t gen σ₀)

theorem congr_all (hi : IsAdic (principalAdicIdeal π)) {σ : G →* GL ι R}
    (hs : σ ∈ F.members) {r : ℕ} (hr : r ≤ w) : modRep π r σ = modRep π r σ₀ := by
  have he := modRep_ext hi w F.dense (F.continuous σ hs) (F.continuous σ₀ F.center) (F.congr σ hs)
  exact MonoidHom.ext fun g => congrArg (GeneralLinearGroup.map (principalAdicReduce π hr))
    (DFunLike.congr_fun he g)

variable [IsTopologicalRing R] [IsDomain R] [IsAdicComplete (principalAdicIdeal π) R]
  (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π))

include hp hi in
theorem mem_mod_source (σ : G →* GL ι R) (hs : σ ∈ F.members) (r : ℕ)
    (z : Cochain G ι (PrincipalAdicQuotient π r)) :
    z ∈ modCochain π r '' (F.source σ hs : Set (Cochain G ι R)) ↔
      CycleAt π r σ z ∧ z ∘ gen ∈ modCochain π r '' (F.L σ hs : Set (Cochain β ι R)) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.1.mod hi r, y ∘ gen, hy.2, rfl⟩
  · rintro ⟨hz,v,hv,he⟩
    obtain ⟨y,hy,hyv⟩ := F.lift hp hi σ hs v hv
    have hy' := hy.mod hi r
    refine ⟨y,⟨hy,hyv.symm ▸ hv⟩,IsMatrixCycle.ext F.dense hy'.cycle hz.cycle hy'.lc hz.lc ?_⟩
    intro i
    exact (congrArg (principalAdicMk π r).mapMatrix (congrFun hyv i)).trans (congrFun he i)

include hp hi in
theorem constant_source (σ : G →* GL ι R) (hs : σ ∈ F.members) (r : ℕ) (hr : r ≤ w) :
    modCochain π r '' (F.source σ hs : Set (Cochain G ι R)) =
      modCochain π r '' (F.source σ₀ F.center : Set (Cochain G ι R)) := by
  ext z
  rw [F.mem_mod_source hp hi, F.mem_mod_source hp hi, F.constant σ hs r hr]
  apply and_congr_left
  intro _
  have he := F.congr_all hi hs hr
  exact ⟨fun hz => ⟨hz.lc, hz.tr, he ▸ hz.cycle⟩,
    fun hz => ⟨hz.lc, hz.tr, he.symm ▸ hz.cycle⟩⟩

include hp hi in
theorem correct_source (σ : G →* GL ι R) (hs : σ ∈ F.members) (a : ℕ) (ha : d ≤ a)
    (r : ℕ) (hr : r ≤ w) (z : Cochain G ι R) (hz : z ∈ F.source σ₀ F.center) :
    ∃ τ ∈ F.members, Corrects π a r z σ τ := by
  have hzm : modCochain π r z ∈ modCochain π r '' (F.source σ hs : Set (Cochain G ι R)) := by
    rw [F.constant_source hp hi σ hs r hr]
    exact ⟨z,hz,rfl⟩
  obtain ⟨y,hy,he⟩ := hzm
  obtain ⟨τ,ht,hc⟩ := F.correct σ hs a ha r hr (y ∘ gen) hy.2
  have har := hr.trans (F.deep.trans ha)
  have hc' := hc.all hp har hi F.dense (F.continuous σ hs) (F.continuous τ ht)
    (fun g => (F.det τ ht g).trans (F.det σ hs g).symm) (hy.1.mod hi r)
  exact ⟨τ,ht,hc'.congr har he⟩

variable [Finite β] [IsDiscreteValuationRing R]

/-- The family defined on the full group, with the same member set
and the same depth as the uniform estimate on generators. -/
def family (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π)) : Family π w d t σ₀ where
  deep := F.deep
  members := F.members
  center := F.center
  continuous := F.continuous
  det := F.det
  congr := fun _ hs g => DFunLike.congr_fun (F.congr_all hi hs le_rfl) g
  lattice := F.lattice hp hi σ₀ F.center
  constant := fun σ hs => ⟨F.lattice hp hi σ hs,F.constant_source hp hi σ hs⟩
  correct := F.correct_source hp hi

include hp hi in
theorem realize : ∃ U : Family π w d t σ₀, U.members = F.members ∧
    (fun z => z ∘ gen) '' (U.lattice.Z : Set (Cochain G ι R)) =
      (F.L σ₀ F.center : Set (Cochain β ι R)) :=
  ⟨F.family hp hi, rfl, F.lattice_restrict hp hi σ₀ F.center⟩

#print axioms family
#print axioms realize

end GeneratorFamily
end NewProof.Local
