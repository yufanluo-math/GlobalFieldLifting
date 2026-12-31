module

public import NewProof.MixedCenters

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The assertions about old primes in the mixed step. In particular,
changes of Frobenius are confined to the marked diagonal primes. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

variable {F : Criterion X ι R}

structure Stable (X : Sites G P B) (mark : ι → B) (F : Criterion X ι R) : Prop where
  conj : ∀ (b : B) (U V : X.decomp b →* GL ι R) (C : GL ι R),
    F b U → (∀ g, V g = C*U g*C⁻¹) → F b V
  diag : ∀ i, ∀ V, F (mark i) V

variable {A₀ : G →* GL ι (trunc I n)}

def Matches (X : Sites G P B) (b : B) (A₀ C : G →* GL ι (trunc I n))
    (δ : G →* Rˣ) (a : ℕ) : Prop :=
  ∀ U : X.decomp b →* GL ι R, OldTarget X b A₀ δ a U →
    ∃ Y ∈ gamma (ι:=ι) I a, ∃ V : X.decomp b →* GL ι R,
      LocalLift (X.decomp b) C δ V ∧ ∀ g, V g = Y * U g * Y⁻¹

omit [DecidableEq P] in
theorem retained (ha : 1 ≤ a) {U : X.decomp b →* GL ι R} (hu : F b U)
    (hd : MarkedAt X b I mark z U) (st : Stable X mark F)
    (keep : Retains X b U A₀ δ a mark z) (lift : Matches X b A₀ C δ a) :
    ∃ V : X.decomp b →* GL ι R, LocalLift (X.decomp b) C δ V ∧
      MarkedAt X b I mark z V ∧ F b V := by
  obtain ⟨V,hV,hdiag,_,fix⟩ := keep
  obtain ⟨Y,hY,W,hw,he⟩ := lift V hV
  refine ⟨W,hw,?_,?_⟩
  · intro i h
    have e := (hd i h).1
    exact ⟨e,(hdiag i e).conj (principal_anti ha (gamma_principal hY)) he⟩
  · apply st.conj b V W Y _ he
    by_cases e : b ∈ Set.range mark
    · obtain ⟨i,rfl⟩ := e
      exact st.diag _ _
    · rwa [fix e]

omit [DecidableEq P] in
theorem Selection.update (D : Selection X S A δ mark z F) (ha : 1 ≤ a)
    (st : Stable X mark F)
    (keep : ∀ v : S, Retains X (D.atPrime v) (D.rep v) A₀ δ a mark z)
    (lift : ∀ b, X.prime b ∈ S → Matches X b A₀ C δ a) :
    Centers X S C δ mark z F := by
  intro v hv
  let l : S := ⟨v,hv⟩
  exact ⟨D.atPrime l,D.at_eq l,retained ha (D.tag l) (D.diag l) st (keep l)
    (lift _ (by rw [D.at_eq]; exact l.property))⟩

omit [DecidableEq P] in
theorem Centers.extend (hC : Centers X S C δ mark z F)
    (marked : ∀ i, X.prime (mark i) ∈ S)
    (extra : ∀ v ∈ S', v ∉ S → ∃ b, X.prime b = v ∧
      ∃ U, LocalLift (X.decomp b) C δ U ∧ F b U) :
    Centers X S' C δ mark z F := by
  intro v hv
  by_cases old : v ∈ S
  · exact hC v old
  obtain ⟨b,rfl,U,hu,ht⟩ := extra v hv old
  exact ⟨_,rfl,U,hu,fun i h => False.elim (old (h.symm ▸ marked i)),ht⟩

#print axioms Selection.update
end NewProof.Mixed
end
