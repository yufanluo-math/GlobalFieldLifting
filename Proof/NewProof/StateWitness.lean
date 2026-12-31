module

public import NewProof.FreshTarget
public import NewProof.StateMarks

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Local witnesses for the new height. At old primes we lift the
conjugator to the full precision, and at new primes we realize the
signed elementary generator through that same full precision. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]
variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D] [Fintype L]
    {t : L → B} {b : B} {θ : G →* Vec D (p^r)} {u : Shape D ι k h}
    {V : X.decomp b →* GL ι (Alg D k h)}


def Witness (W : Base X σ ρ ε p r h) (θ : G →* Vec D (p^r))
    (U : G →* GL ι (Alg D k j)) (le : j ≤ h) (b : B) (u : Shape D ι k h) : Prop :=
  ∃ V : X.decomp b →* GL ι (Alg D k h), Target W θ b u V ∧
    ∀ g : X.decomp b, redGL le (V g) = U g

namespace State
variable (A : State W D t j) {U : G →* GL ι (Alg D k (j+1))} (le : j+1 ≤ h)

theorem keep (i : L) {C : GL ι (Alg D k (j+1))}
    (hc : C ∈ gamma (aug D k (j+1)) j)
    (he : ∀ x : X.decomp (t i), U x = C * redGL le (A.localRep i x) * C⁻¹) :
    Witness W A.θ U le (t i) (A.label i) := by
  obtain ⟨B,hB⟩ := surj_GL (Nat.le_add_left 1 j) le C
  have hb : B ∈ principal (aug D k h) 1 := by
    rw [principal_iff W.hh,← red_res (Nat.le_add_left 1 j) le,hB]
    exact (principal_iff _).mp (principal_anti A.hj (gamma_principal hc))
  refine ⟨byMatrix B (A.localRep i),(A.target i).conj hb,?_⟩
  intro g
  change redGL le (B * A.localRep i g * B⁻¹) = U g
  rw [map_mul,map_mul,map_inv,hB,he]

variable [Finite E] [Finite k]

theorem add_new (out : X.prime b ∉ places X t) (sp : X.Split σ.ker b)
    (hf : ε (X.φ b) = 1) (ht : A.θ (X.φ b) = 1)
    (hc : IsLocallyConstant U) (pr : ∀ g, redGL (Nat.le_succ j) (U g) = A.A g)
    (hφ : U (X.φ b) = 1) (a : Tag D ι k j)
    (hτ : U (X.τ b) = generator a ∨ U (X.τ b) = (generator a)⁻¹) :
    ∃ u : Shape D ι k h, Witness W A.θ U le b u := by
  have ho : X.prime b ∉ W.init := fun e => out (A.old e)
  have hs : X.Split (ρ.ker ⊓ ε.ker) b :=
    le_inf ((show X.decomp b ≤ σ.ker from sp).trans W.large)
      ((W.tame b ho).unramified W.ext (W.ext_ram b ho) hf)
  have hr (g) : resGL (Nat.le_add_left 1 j) (U g) = ρ g := by
    rw [← red_res A.hj (Nat.le_succ j),pr,A.residual]
  have hx : A.θ (X.τ b) = 1 := A.supt b out _ (X.τmem b)
  obtain ⟨n,en⟩ : ∃ n : Bool, U (X.τ b) = extraMatrix (j+1) a n := by
    rcases hτ with e | e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  let u : Shape D ι k h := .extra j A.hj le a n
  refine ⟨u,fresh_target ho hs A.ct ht (u := u) hx _ le U hc hr hφ ?_⟩
  exact en.trans (red_extra le a n).symm

#print axioms keep
#print axioms add_new
end State
end NewProof.Trunc
end
