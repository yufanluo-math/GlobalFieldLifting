module

public import NewProof.InertiaLift

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 5.1. All lifting and paired-prime assertions are conclusions.
The compact trace input is uniform in the enlarged finite support. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

variable {π : E →* J} {s : G → E} {c : G → G → M} {r : B}
  {ι : Kernel M π.ker}

variable [DecidableEq P] [Fact p.Prime] {inv : Invariants X p} {t : L → B} {q : I → B}

structure Inputs (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (inv : Invariants X p) (S : Finset P) where
  cheb : Chebotarev X
  cont : IsLocallyConstant (σ : G → Γ)
  frob : ∀ r, X.prime r ∉ S → σ (X.φ r) = 1 → X.Split σ.ker r
  inertia : InertiaFacts X p S
  free : ∀ r, X.prime r ∉ S → UnramifiedFree X r
  local_data : ∀ r, X.prime r ∉ S → X.Split σ.ker r → SplitCup.Facts X r p p (inv r)
  unram : ∀ r, X.prime r ∉ S → X.Split σ.ker r → UnramifiedInvariant X r inv
  compact : ∀ (L : Type) [Fintype L] (t : L → B), X.Distinct t → S ⊆ places X t →
    CompactTrace X σ ρ χ inv t

omit [TopologicalSpace G] [Fact p.Prime] [Fintype I] in
theorem distinct_union (dt : X.Distinct t) (dq : X.Distinct q) (out : X.Avoids q (places X t)) :
    X.Distinct (Sum.elim t q) := by
  intro x y e
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (dt e)
    | inr j => exact False.elim (out j (mem_image.mpr ⟨i,mem_univ _,e⟩))
  | inr i =>
    cases y with
    | inl j => exact False.elim (out i (mem_image.mpr ⟨j,mem_univ _,e.symm⟩))
    | inr j => exact congrArg Sum.inr (dq e)

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Finite E] [Finite J] [Finite M]

theorem lemma_5_1 (ar : Inputs X σ ρ χ inv (places X t)) (dt : X.Distinct t)
    (hd : IsLocallyConstant (D : G → J)) (hu : X.Supported (places X t) D)
    (le : D.ker ≤ σ.ker) (act : Action π ι D σ ρ)
    (sec : SectionAt X π D (places X t) s) (d : ∀ j, LocalLift X π D (t j))
    (old : CompactTrace X σ ρ χ inv t)
    (ann : ∀ η, Inflated D η.val → old.pair _ _ (actual_cone act sec d) η = 0)
    (v : I → M) (span : Submodule.span A (Set.range v) = ⊤)
    (g : I → J) (lift : ∀ i, ∃ x, σ x = 1 ∧ D x = g i)
    (avoid : Finset P) :
    ∃ (q : I ⊕ I → B) (R : G →* E), X.Distinct q ∧ X.Avoids q (places X t ∪ avoid) ∧
      IsLocallyConstant (R : G → E) ∧ X.Supported (places X t ∪ places X q) R ∧
      (∀ x, π (R x) = D x) ∧
      (∀ j, ∃ k ∈ π.ker, ∀ x : X.decomp (t j), R x = k * (d j).hom x * k⁻¹) ∧
      ∀ i, X.Split σ.ker (q i) ∧ D (X.φ (q i)) = both g i ∧ R (X.τ (q i)) = ι.inc (signed v i) := by
  let : Finite (tests X σ ρ χ (places X t)) := old.finite
  have z := actual_cone act sec d
  obtain ⟨q,dq,fresh,sp,fr,kill⟩ := paired_primes ar.cheb ar.cont ar.frob hd le v span g lift
    (old.pair _ _ z) ann avoid
  have out : X.Avoids q (places X t) := fun i h => fresh i (mem_union_left _ h)
  let big := ar.compact _ (Sum.elim t q) (distinct_union dt dq out) more_support
  let h i := ar.local_data _ (out i) (sp i)
  obtain ⟨e,un,ref⟩ := reference_lifts hd hu act sec out (fun i => ar.free _ (out i))
  obtain ⟨u,ex⟩ := exact_after_enlargement h ar.inertia out sp
    (fun i => ar.unram _ (out i) (sp i)) old big z ref (signed v) kill
  obtain ⟨R,lc,supp,proj,conj,inertia⟩ :=
    extract_lift sec act d e un sp (localChange h u (signed v)) ex
  refine ⟨q,R,dq,fresh,lc,supp,proj,conj,fun i => ⟨sp i,fr i,?_⟩⟩
  simpa only [localChange,SplitCup.at_inertia] using inertia i

#print axioms lemma_5_1
end NewProof.Inertia
end
