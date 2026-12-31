module

public import NewProof.BootstrapState

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Producing the hypotheses of Lemma 6.3, for any auxiliary character
unramified outside the initial support, including the full cyclotomic one. -/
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

omit [Finite (IsLocalRing.ResidueField R)] in
theorem marked (u : Kind ι κ) :
    ∃ i, X.prime (t i) ∉ W.init ∧ A.label i = .marked () u := by
  obtain ⟨f,_,hf⟩ := A.marks
  exact ⟨_,hf ((),u)⟩

theorem root_value (N : ↥(roots ι κ)) :
    ∃ Z : Matrix ι ι R, (Ideal.Quotient.mk 𝔪).mapMatrix Z = N.val ∧
      (B.put (first B.pos () (.inl N))).val = 1 + (proj 𝔪 h).mapMatrix (π • Z) := by
  choose x hx using fun i j => Ideal.Quotient.mk_surjective (B.const (N.val i j))
  refine ⟨Matrix.of x,?_,?_⟩
  · ext i j
    exact (congrArg (res 𝔪 B.pos) (hx i j)).trans (B.const_res _)
  · rw [first,put_line,eval_var,line_val]
    congr 1
    ext i j
    change proj 𝔪 h π * B.const (N.val i j) = proj 𝔪 h (π * x i j)
    rw [map_mul]
    exact congrArg (proj 𝔪 h π * ·) (hx i j).symm

theorem diagonal_value (i : ι) :
    (B.put (first B.pos () (.inr i))).val = 1 + (proj 𝔪 h).mapMatrix (single i i π) := by
  rw [put_first,pivot_map,pivot_val,RingHom.mapMatrix_apply,Matrix.map_single]
  change 1 + single i i (proj 𝔪 h B.zeta.val - 1) = _
  rw [B.val,map_add,map_one,add_sub_cancel_left]

variable {F : Type} [Group F] {χ : G →* F}

theorem general_mark (i : L) (e : X.prime (t i) ∉ W.init)
    (Z : Matrix ι ι R)
    (hz : (B.put ((A.label i).inertia B.pos)).val = 1 + (proj 𝔪 h).mapMatrix Z) :
    AtMark W.two W.two (B.initial A) (B.initial A) (X.τ (t i)) Z := by
  obtain ⟨_,_,_,C,hc,he⟩ := B.at_fresh A i e
  exact ⟨rfl,GeneralLinearGroup.map (proj 𝔪 h) C,_,hc,hz,he⟩

theorem marks [Module (ZMod p) (R ⧸ IsLocalRing.maximalIdeal R)] (i₀ : ι)
    (hs : X.Supported W.init χ) :
    Nonempty (Mixed.Marks p π W.two (B.initial A) (B.determinant d A) χ) := by
  let : Module (ZMod p) κ := ‹Module (ZMod p) (R ⧸ 𝔪)›
  refine ⟨⟨roots ι κ,roots_span (k:=κ) p i₀,?_,?_⟩⟩
  · intro N hn
    obtain ⟨i,e,hi⟩ := marked A (.inl ⟨N,hn⟩)
    obtain ⟨Z,hZ,hz⟩ := B.root_value ⟨N,hn⟩
    refine ⟨X.τ (t i),Z,hZ,?_,hs _ e _ (X.τmem _),B.general_mark A i e _ ?_⟩
    · have ht := (B.at_fresh A i e).2.2.1
      rw [det_apply,W.ext_ram _ e _ (X.τmem _),ht,hi,Shape.value,map_one,map_one,one_mul]
    · rw [hi,Shape.inertia]; exact hz
  · intro l
    obtain ⟨i,e,hi⟩ := marked A (.inr l)
    refine ⟨X.τ (t i),hs _ e _ (X.τmem _),B.general_mark A i e _ ?_⟩
    rw [hi,Shape.inertia,diagonal_value]

theorem lemma_6_3 [Module (ZMod p) (R ⧸ IsLocalRing.maximalIdeal R)] (i₀ : ι)
    (hs : X.Supported W.init χ) {m : ℕ} (hm : 2 ≤ m)
    (C : G →* GL ι (trunc 𝔪 m)) (ha : Agree W.two hm (B.initial A) C)
    (hd : ∀ g, GeneralLinearGroup.det (C g) = umap (proj 𝔪 m) (B.determinant d A g)) :
    (joint ρ (B.determinant d A) χ).map C = gamma (layerIdeal 𝔪 m) 1 ∧
      DiagonalInertia (layerIdeal 𝔪 m) (proj 𝔪 m π) C χ := by
  obtain ⟨M⟩ := B.marks d A i₀ hs
  exact M.full i₀ B.uniform ha (ha.residual (by decide) (B.initial_res A)) hd

#print axioms lemma_6_3
end Parameters
end NewProof.Bootstrap
end
