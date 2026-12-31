module

public import NewProof.MovingNumberAdjust
public import NewProof.MovingNumberExtract
public import NewProof.TemporaryLiterature

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The precise split exactness used by both moving lemmas

Compact duality is applied only to the regular module with its
natural twisted dual, once on the enlarged list of places.
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia Finset
set_option maxRecDepth 7700
set_option maxHeartbeats 280000
variable {G P B Γ I J : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  {S S' : Finset P} {r : B} [Fintype I] [Fintype J]
local notation "A" => ZMod m
local notation "U" => Row Γ A
variable [DecidableEq P] [Finite Γ] [NeZero m] {inv : Invariants X m}
  {Sa : Finset P} {ε : G →* (ZMod m)ˣ}
  (C : Temporary.CompactDuality X Sa ε inv)
  (hs : Sa ⊆ S) (lc : IsLocallyConstant σ) (he : χ.comp σ = ε)
  (sup : X.Supported S σ)

include C hs lc he sup in
theorem trace_exists (t : J → B) (dt : X.Distinct t)
    (h : S ⊆ places X t) :
    Nonempty (CompactTrace X σ (regular Γ m) χ inv t) :=
  C Γ _ σ χ (regular Γ m) J t lc he dt (hs.trans h)
    (fun b hb => sup b (fun e => hb (h e)))

omit [Fintype I] [Fintype J] in
include C hs lc he sup in
theorem finite_tests (cover : Function.Surjective X.prime) (S' : Finset P) (h : S ⊆ S') :
    FiniteH1 X σ χ S' := by
  obtain ⟨t,dt,e⟩ := cover_list cover S'
  have h' := trace_exists C hs lc he sup t dt (h.trans e.ge)
  obtain ⟨T⟩ := h'
  rw [← e]
  exact finiteH1 T.finite

variable [Fact p.Prime]
  (H : ∀ r, X.prime r ∉ S → X.Split σ.ker r → SplitCup.Facts X r p m (inv r))

omit [Fintype I] [Fintype J] in
include C hs lc he sup in
theorem split_exact (cover : Function.Surjective X.prime) (dc : Conjugate X)
    (free : ∀ r, X.prime r ∉ S → UnramifiedFree X r) (ram : InertiaFacts X p S)
    (hm : ∃ k, m = p^k) :
    SplitExactness (SplitCup.pairing inv H χ) := by
  intro I _ T r dt out sp hr sr f a orth
  obtain ⟨t,d,e⟩ := cover_list cover S
  have hro : X.prime r ∉ S := fun h => hr (mem_union_left _ h)
  have dL : X.Distinct (listBranches t T r) :=
    distinct_list d dt (by rw [e]; exact out) (by rw [e]; exact hr)
  have hS : S ⊆ places X (listBranches t T r) := by
    rw [list_places,e]
    exact subset_union_left.trans (subset_insert _ _)
  obtain ⟨tr⟩ := trace_exists C hs lc he sup _ dL hS
  obtain ⟨b,ba,ex⟩ := adjust f a sp sr tr (H r hro sr) (free r hro) ram hro hm (by
    rw [e]
    exact orth)
  obtain ⟨z,hz,h₀,hu,ht,hb⟩ := extract f b dc sp sr ex
  rw [e] at h₀ hu
  exact ⟨z,hz,h₀,hu,ht,fun g hg => (hb g).trans (ba g hg)⟩

#print axioms split_exact
#print axioms finite_tests
end NewProof.Moving.Number
