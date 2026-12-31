module

public import NewProof.FiniteLattice
public import NewProof.LocalFamilyExact

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reading a local rank intrinsically

If the group has order two, the rank of any local family is
twice the product of the two sign multiplicities of each member.
Those multiplicities are counted in a characteristic-zero eigenbasis.
-/
noncomputable section
namespace NewProof.Local
open Matrix
set_option maxRecDepth 5800
set_option maxHeartbeats 930000
variable {G ι R : Type} [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  {π : R} {σ : G →* GL ι R} {w a d t : ℕ}

def Family.atDepth (F : Family π w d t σ) (le : d ≤ a) : Family π w a t σ where
  deep := F.deep.trans le
  members := F.members
  center := F.center
  continuous := F.continuous
  det := F.det
  congr := F.congr
  lattice := F.lattice
  constant := F.constant
  correct τ h A hA := F.correct τ h A (le.trans hA)

def SignRank (σ : G →* GL ι R) (t : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E],
    ∃ (c : G) (b : Module.Basis ι E (ι → E)) (s : ι → Bool),
      c ≠ 1 ∧ (∀ g, g = 1 ∨ g = c) ∧
      (∀ i, ((GeneralLinearGroup.map (algebraMap R E)) (σ c)).val.mulVecLin (b i) =
        (if s i then (1 : E) else -1) • b i) ∧
      t = 2 * Fintype.card {i : ι // s i = true} * Fintype.card {i : ι // s i = false}

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [IsTopologicalRing R] [T2Space G]

theorem Lattice.sign_rank (A : Lattice π t σ) (hp : Irreducible π) (h : Nat.card G = 2) :
    SignRank σ t := by
  intro E _ _ _ _
  let : Finite G := Nat.finite_of_card_ne_zero (h.symm ▸ (by decide : (2:ℕ) ≠ 0))
  let : DiscreteTopology G := inferInstance
  obtain ⟨c,hc,_⟩ := (Nat.card_eq_two_iff' (1:G)).mp h
  have hall (g : G) : g = 1 ∨ g = c := by
    by_cases hg : g = 1
    · exact Or.inl hg
    · exact Or.inr (((Nat.card_eq_two_iff' (1:G)).mp h).unique hg hc)
  have hs : c*c = 1 := by rw [← pow_two,← h]; exact pow_card_eq_one'
  obtain ⟨b,s,he,d,_,⟨F⟩⟩ := real_family E hp c hc hs hall σ 1 (by decide)
  exact ⟨c,b,s,hc,hall,he,(A.canonical hp F.lattice).2⟩

theorem Family.sign_rank (F : Family π w d t σ) (hp : Irreducible π)
    (h : Nat.card G = 2) (τ : G →* GL ι R) (ht : τ ∈ F.members) :
    SignRank τ t := by
  obtain ⟨A,_⟩ := F.constant τ ht
  exact A.sign_rank hp h

#print axioms Family.sign_rank
end NewProof.Local
end
