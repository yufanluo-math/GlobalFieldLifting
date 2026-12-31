module

public import NewProof.MixedExactMarks
public import NewProof.BootstrapSelection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The precise inertia-only hypotheses at the marked indices chosen
by the earlier specialization. No global congruence of Pₘ with Pₕ
is required here. -/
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

namespace Parameters

variable {F : Type} [Group F] {χ : G →* F}
    {m : ℕ} {Pm : G →* GL ι (trunc (IsLocalRing.maximalIdeal R) m)}

/-- Agreement only at each chosen marked inertia generator. -/
def AtInertia (B : Parameters R π p r h) (A : State W Unit t h) (hm : 2 ≤ m)
    (Pm : G →* GL ι (trunc (IsLocalRing.maximalIdeal R) m)) : Prop :=
  ∀ u : Kind ι κ, let τ := X.τ (t (A.marks.choose ((),u)))
    GeneralLinearGroup.map (red 𝔪 hm) (Pm τ) =
      GeneralLinearGroup.map (red 𝔪 W.two) (B.initial A τ)

theorem marked_values [Module (ZMod p) (R ⧸ IsLocalRing.maximalIdeal R)]
    (i₀ : ι) (hs : X.Supported W.init χ) (hm : 2 ≤ m)
    (ha : AtInertia B A hm Pm) :
    Nonempty (MarkedValues p π W.two hm (B.initial A) Pm (B.determinant d A) χ) := by
  let : Module (ZMod p) κ := ‹Module (ZMod p) (R ⧸ 𝔪)›
  refine ⟨⟨roots ι κ,roots_span (k:=κ) p i₀,?_,?_⟩⟩
  · intro N hn
    let u : Kind ι κ := .inl ⟨N,hn⟩
    let i := A.marks.choose ((),u)
    obtain ⟨e,hi⟩ := A.marks.choose_spec.2 ((),u)
    obtain ⟨Z,hZ,hz⟩ := B.root_value ⟨N,hn⟩
    refine ⟨X.τ (t i),Z,hZ,?_,hs _ e _ (X.τmem _),ha u,(B.general_mark A i e _ ?_).2⟩
    · have ht := (B.at_fresh A i e).2.2.1
      rw [det_apply,W.ext_ram _ e _ (X.τmem _),ht,hi,Shape.value,map_one,map_one,one_mul]
    · rw [hi,Shape.inertia]
      exact hz
  · intro l
    let i := index A l
    have e : X.prime (t i) ∉ W.init := diag_out A l
    refine ⟨X.τ (t i),hs _ e _ (X.τmem _),ha (.inr l),(B.general_mark A i e _ ?_).2⟩
    rw [diag_label,Shape.inertia,diagonal_value]

#print axioms marked_values
end Parameters
end NewProof.Bootstrap
end
