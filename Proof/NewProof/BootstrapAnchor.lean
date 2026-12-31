module

public import NewProof.BootstrapSelection
public import NewProof.MixedAnchor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! End of §6. Combine Proposition 6.2, the one-variable specialization,
and the marked-prime calculation. The support, determinant and all the
old local centers are fixed before the depth needed by §10 is chosen. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R

variable [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
  [CharP (IsLocalRing.ResidueField R) p] {q : ℕ}

open NewProof.Inertia NewProof.Mixed Finset
variable {G P Y Γ E L : Type} [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E]
    [DecidableEq P] {X : Sites G P Y} {σ : G →* Γ} {ε : G →* E}
    {ρ : G →* GL ι (IsLocalRing.ResidueField R)}
    {W : Base X σ ρ ε p r h} [Fintype L] {t : L → Y}
    (B : Parameters R π p r h) (d : E →* Rˣ) (A : State W Unit t h)

variable [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)]

variable [Module (ZMod p) (R ⧸ IsLocalRing.maximalIdeal R)]
    {F : Criterion X ι R}

/-- The old local conditions at the chosen coefficient extension. -/
structure Originals (B : Parameters R π p r h) (W : Base X σ ρ ε p r h)
    (d : E →* Rˣ) (F : Criterion X ι R) : Prop where
  det : ∀ g, umap (proj 𝔪 h) (d (ε g)) =
    GeneralLinearGroup.det (GeneralLinearGroup.map B.const (ρ g))
  old : ∀ v ∈ W.init, ∃ b, X.prime b = v ∧ ∃ U : X.decomp b →* GL ι R,
    Integral ((GeneralLinearGroup.map B.const).comp (ρ.comp (X.decomp b).subtype))
      ((d.comp ε).comp (X.decomp b).subtype) U ∧
    ∀ C ∈ principal (ι:=ι) 𝔪 1, ∀ V : X.decomp b →* GL ι R,
      (∀ g, V g = C * U g * C⁻¹) → F b V
  aux : ∀ b, X.prime b ∉ W.init → ∀ V, F b V

open Parameters

theorem specialize_anchor (init : Originals B W d F)
    (f : ℤ_[p] →+* R) (hc : Change X) (i₀ : ι) :
    Nonempty (Anchor X W.init (places X t) p π W.two ρ (B.determinant d A)
      (B.initial A) (diag A) B.zeta F) := by
  obtain ⟨c⟩ := (B.centers d A f hc F init.old init.aux).select
  exact ⟨⟨A.old,B.uniform,W.ram,B.initial_lc A,B.initial_supp A,
    B.determinant_lc d A,B.determinant_supp d A,B.initial_res A,B.initial_det d A init.det,
    diag_dist A,diag_mem A,diag_out A,B.diag_det d A,B.diag_frob d A,
    fun χ hs => B.marks d A i₀ hs,c⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Fintype Γ] [Finite E]

theorem bootstrap (Z : Sources W) (init : Originals B W d F)
    (f : ℤ_[p] →+* R) (hc : Change X) (i₀ : ι) :
    ∃ (S₀ : Finset P) (δ : G →* Rˣ) (P₀ : G →* GL ι (trunc 𝔪 h)) (mark : ι → Y),
      Finite δ.range ∧
      Nonempty (Anchor X W.init S₀ p π W.two ρ δ P₀ mark B.zeta F) := by
  obtain ⟨L,inst,t,⟨A⟩⟩ := proposition_6_2 Z i₀ W.two le_rfl Unit
  exact ⟨_,_,_,_,B.finite_det d A,specialize_anchor B d A init f hc i₀⟩

#print axioms specialize_anchor
#print axioms bootstrap
end NewProof.Bootstrap
end
