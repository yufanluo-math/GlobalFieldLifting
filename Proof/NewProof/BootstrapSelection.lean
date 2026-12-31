module

public import NewProof.BootstrapAux
public import NewProof.BootstrapOld
public import NewProof.MixedCenters

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Record the actual diagonal primes, their full determinant values
and the integral lifts at every prime at height h. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R

variable [Fact p.Prime]
  [CharP (IsLocalRing.ResidueField R) p] {q : ℕ}

open NewProof.Inertia NewProof.Mixed Finset
variable {G P Y Γ E L : Type} [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E]
    [DecidableEq P] {X : Sites G P Y} {σ : G →* Γ} {ε : G →* E}
    {ρ : G →* GL ι (IsLocalRing.ResidueField R)}
    {W : Base X σ ρ ε p r h} [Fintype L] {t : L → Y}
    (B : Parameters R π p r h) (d : E →* Rˣ) (A : State W Unit t h)

namespace Parameters

def index (A : State W Unit t h) (i : ι) : L := A.marks.choose ((),.inr i)

def diag (A : State W Unit t h) : ι → Y := t ∘ index A

theorem diag_label (i : ι) : A.label (index A i) = .marked () (.inr i) :=
  (A.marks.choose_spec.2 ((),.inr i)).2

theorem diag_out (i : ι) : X.prime (diag A i) ∉ W.init :=
  (A.marks.choose_spec.2 ((),.inr i)).1

theorem diag_mem (i : ι) : X.prime (diag A i) ∈ places X t :=
  mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem diag_dist : X.Distinct (diag A) := by
  intro i j e
  exact Sum.inr.inj (congrArg Prod.snd (A.marks.choose_spec.1
    (show A.marks.choose ((),.inr i) = A.marks.choose ((),.inr j) from A.dist e)))

variable [Finite (IsLocalRing.ResidueField R)]

theorem diag_det (i : ι) : B.determinant d A (X.τ (diag A i)) = B.zeta := by
  have ho := diag_out A i
  have ht : A.θ (X.τ (diag A i)) = (A.label (index A i)).value (p^r) :=
    (B.at_fresh A (index A i) ho).2.2.1
  rw [det_apply,W.ext_ram _ ho _ (X.τmem _),map_one,one_mul,ht,diag_label,
    Shape.value,char_axis]

theorem diag_frob (i : ι) : B.determinant d A (X.φ (diag A i)) = 1 := by
  have ho := diag_out A i
  have hφ : A.θ (X.φ (diag A i)) = 1 := (B.at_fresh A (index A i) ho).2.1
  have hz : ε (X.φ (diag A i)) = 1 :=
    ((splitting A _ ho) (X.φmem _)).2
  rw [det_apply,hz,hφ,map_one,map_one,one_mul]

variable [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)]

theorem auxiliary_center (f : ℤ_[p] →+* R) (i : L) (e : X.prime (t i) ∉ W.init) :
    ∃ U : X.decomp (t i) →* GL ι R,
      LocalLift (X.decomp (t i)) (B.initial A) (B.determinant d A) U ∧
        MarkedAt X (t i) 𝔪 (diag A) B.zeta U := by
  by_cases hit : ∃ l, i = index A l
  · obtain ⟨l,rfl⟩ := hit
    obtain ⟨U,hu,hd⟩ := B.at_diagonal d A _ l e (diag_label A l)
    refine ⟨U,hu,?_⟩
    intro j he
    obtain rfl : l = j := diag_dist A he
    exact ⟨rfl,hd⟩
  · obtain ⟨U,hu⟩ := B.at_auxiliary d A f i e
    exact ⟨U,hu,fun l he => False.elim (hit ⟨l,A.dist he⟩)⟩

/-- The old tags may include the analytic coordinates at p, after
a change of basis congruent to the identity. -/
theorem centers (f : ℤ_[p] →+* R) (hc : Change X)
    (F : Criterion X ι R)
    (old : ∀ v ∈ W.init, ∃ b, X.prime b = v ∧ ∃ U : X.decomp b →* GL ι R,
      Integral ((GeneralLinearGroup.map B.const).comp (ρ.comp (X.decomp b).subtype))
        ((d.comp ε).comp (X.decomp b).subtype) U ∧
      ∀ C ∈ principal (ι:=ι) 𝔪 1, ∀ V : X.decomp b →* GL ι R,
        (∀ g, V g = C * U g * C⁻¹) → F b V)
    (aux : ∀ b, X.prime b ∉ W.init → ∀ V, F b V) :
    Centers X (places X t) (B.initial A) (B.determinant d A) (diag A) B.zeta F := by
  intro v hv
  by_cases ho : v ∈ W.init
  · obtain ⟨b,rfl,U,hu,hF⟩ := old v ho
    obtain ⟨C,hC,V,hV,e⟩ := B.at_original d A b ho hc U hu
    refine ⟨b,rfl,V,hV,?_,hF C hC V e⟩
    exact fun l he => False.elim (diag_out A l (he ▸ ho))
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨U,hu,hd⟩ := B.auxiliary_center d A f i ho
    exact ⟨_,rfl,U,hu,hd,aux _ ho U⟩

#print axioms centers
#print axioms diag_det
end Parameters
end NewProof.Bootstrap
end
