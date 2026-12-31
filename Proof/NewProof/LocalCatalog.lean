module

public import NewProof.LocalFrames
public import NewProof.LocalSupport
public import NewProof.LocalSites
public import NewProof.MovingStart

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite supports for selected integral lifts and for arbitrary finite
quotients, in the actual Sites model used in the induction. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.ProfCoh Matrix IsLocalRing

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {H : Type} [Group H]

def allPlaces (S : Finset (FinPlace K)) : Finset (Place K) := by
  classical
  exact S.image Sum.inl ∪ (Finset.univ.image Sum.inr : Finset (Place K))

@[simp] theorem inl_allPlaces {S : Finset (FinPlace K)} {v : FinPlace K} :
    Sum.inl v ∈ allPlaces S ↔ v ∈ S := by
  classical
  simp [allPlaces]

@[simp] theorem inr_allPlaces (S : Finset (FinPlace K)) (w : InfinitePlace K) :
    Sum.inr w ∈ allPlaces S := by
  classical
  simp [allPlaces]

def enlarged (S : Finset (FinPlace K)) (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    {A : Gal(Ω/K) →* H} (ha : IsLocallyConstant A) : Finset (FinPlace K) :=
  (S.finite_toSet.union (ramification_finite j ha)).toFinset

@[simp] theorem mem_enlarged {S : Finset (FinPlace K)} {j : ∀ v : FinPlace K, FinEmbedding Ω v}
    {A : Gal(Ω/K) →* H} {ha : IsLocallyConstant A} {v : FinPlace K} :
    v ∈ enlarged S j ha ↔ v ∈ S ∨ v ∈ ramification j A :=
  Set.Finite.mem_toFinset _

def chosen (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w) :
    Place K → Branch K Ω
  | .inl v => .finite v (j v) 0
  | .inr w => .infinite w (l w)

namespace Orientation
variable (M : Orientation K)

theorem chosen_prime (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w) (v : Place K) :
    (M.sites Ω).prime (chosen j l v) = v := by cases v <;> rfl

theorem chosen_distinct (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w) (S : Finset (Place K)) :
    (M.sites Ω).Distinct (fun v : S => chosen j l v.val) := by
  intro v w he
  apply Subtype.ext
  simpa only [Function.comp_apply, M.chosen_prime] using he

theorem supported_iff (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (A : Gal(Ω/K) →* H) (S : Finset (FinPlace K)) :
    (M.sites Ω).Supported (allPlaces S) A ↔ ramification j A ⊆ (S : Set (FinPlace K)) := by
  constructor
  · intro h v hv
    by_contra he
    apply hv
    intro g hg
    exact h (.finite v (j v) 0) (fun h => he (inl_allPlaces.mp h)) _ ⟨g,hg,rfl⟩
  · intro h b hb
    cases b with
    | infinite w l => exact (hb (inr_allPlaces S w)).elim
    | finite v i z =>
      have hu : finInertia v ≤ (A.comp (atFin (j v))).ker := by
        by_contra he
        exact hb (inl_allPlaces.mpr (h he))
      rintro _ ⟨g,hg,rfl⟩
      exact unramified_independent v (j v) i A hu hg

theorem supported_enlarged (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    {A : Gal(Ω/K) →* H} (ha : IsLocallyConstant A) (S : Finset (FinPlace K)) :
    (M.sites Ω).Supported (allPlaces (enlarged S j ha)) A :=
  (M.supported_iff j A _).mpr (fun _ h => mem_enlarged.mpr (Or.inr h))

theorem frob_splits {A : Gal(Ω/K) →* H} (ha : IsLocallyConstant A)
    (S : Finset (Place K)) (hall : ∀ w : InfinitePlace K, Sum.inr w ∈ S)
    (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S)
    (hu : ∀ g ∈ (M.sites Ω).inertia b, A g = 1)
    (hf : A ((M.sites Ω).φ b) = 1) : (M.sites Ω).Split A.ker b := by
  cases b with
  | infinite w l => exact (hb (hall w)).elim
  | finite v i z =>
    have h := (M.unramified v i z).unique (A.comp (atFin i)) 1
      (ha.comp_continuous (continuous_decompHom i)) IsLocallyConstant.one
      (fun x hx => hu _ ⟨x,hx,rfl⟩) (fun _ _ => rfl) hf
    rintro _ ⟨g,rfl⟩
    exact DFunLike.congr_fun h g

theorem finiteQuotient {A : Gal(Ω/K) →* H} (ha : IsLocallyConstant A)
    {S : Finset (Place K)} (hall : ∀ w : InfinitePlace K, Sum.inr w ∈ S) :
    Moving.FiniteQuotient (M.sites Ω) A S where
  cont := ha
  support := ⟨_,M.supported_enlarged (fun _ => IsAlgClosed.lift) ha ∅⟩
  frob := M.frob_splits ha S hall

end Orientation

#print axioms Orientation.finiteQuotient

end NewProof.Local
