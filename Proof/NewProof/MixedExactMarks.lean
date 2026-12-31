module

public import NewProof.MixedHeights

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single arbitrary input for Lemma 8.2. To apply the finite
congruence argument, the initial matrix is the reduction of the given
input to height two. Its marked values alone are prescribed. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix
variable {R ι G E : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group G] [Group E]
  {I : Ideal R} {π : R} {m h p : ℕ} {δ : G →* Rˣ} {ε : G →* E}
  {P₀ : G →* GL ι (trunc I h)} {A : G →* GL ι (trunc I m)}
  {hh : 2 ≤ h} {hm : 2 ≤ m}

abbrev firstTwo (hm : 2 ≤ m) (A : G →* GL ι (trunc I m)) : G →* GL ι (trunc I 2) :=
  (GeneralLinearGroup.map (red I hm)).comp A

theorem firstTwo_agree (hm : 2 ≤ m) (A : G →* GL ι (trunc I m)) :
    Agree le_rfl hm (firstTwo hm A) A :=
  fun g => red_chain I le_rfl hm (A g)

theorem firstTwo_mark {τ : G} {Y : Matrix ι ι R} (ht : AtMark hm hh A P₀ τ Y) :
    AtMark le_rfl le_rfl (firstTwo hm A) (firstTwo hm A) τ Y := by
  obtain ⟨he,C,D,hc,hd,hp⟩ := ht
  let f := GeneralLinearGroup.map (n:=ι) (red I hh)
  refine ⟨rfl,f C,f D,?_,?_,?_⟩
  · exact (res_chain I (by decide : 1 ≤ 2) hh C).trans hc
  · change (red I hh).mapMatrix D.val = _
    rw [hd,map_add,map_one]
    rfl
  · change GeneralLinearGroup.map (red I hm) (A τ) = _
    rw [he,hp,map_mul,map_mul,map_inv]

variable [NeZero p] [Module (ZMod p) (R ⧸ I)]

/-- All terms of this input are evaluated at the chosen generators. -/
structure MarkedValues (p : ℕ) [NeZero p] [Module (ZMod p) (R ⧸ I)] (π : R)
    (hh : 2 ≤ h) (hm : 2 ≤ m) (P₀ : G →* GL ι (trunc I h)) (A : G →* GL ι (trunc I m))
    (δ : G →* Rˣ) (ε : G →* E) where
  roots : Set (Matrix ι ι (R ⧸ I))
  span : ∀ Z : Matrix ι ι (R ⧸ I), Z.trace = 0 → Z ∈ Submodule.span (ZMod p) roots
  nilpotent : ∀ Z ∈ roots, ∃ (τ : G) (X : Matrix ι ι R),
    (Ideal.Quotient.mk I).mapMatrix X = Z ∧ δ τ = 1 ∧ ε τ = 1 ∧ AtMark hm hh A P₀ τ (π • X)
  diagonal : ∀ i : ι, ∃ τ : G, ε τ = 1 ∧ AtMark hm hh A P₀ τ (single i i π)

def MarkedValues.two (W : MarkedValues p π hh hm P₀ A δ ε) :
    Marks p π le_rfl (firstTwo hm A) δ ε where
  roots := W.roots
  span := W.span
  nilpotent := by
    intro Z hz
    obtain ⟨τ,X,hx,hd,he,ht⟩ := W.nilpotent Z hz
    exact ⟨τ,X,hx,hd,he,firstTwo_mark ht⟩
  diagonal := by
    intro i
    obtain ⟨τ,he,ht⟩ := W.diagonal i
    exact ⟨τ,he,firstTwo_mark ht⟩

#print axioms MarkedValues.two
end NewProof.Mixed
