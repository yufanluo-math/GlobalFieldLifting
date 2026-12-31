module

public import NewProof.FramedEntries
public import NewProof.FramedAnalytic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The analytic assertion in the original matrix frame

Both the centre and all nearby points are actual representations.
The inverse map selects a fixed list of matrix entries. It applies
to every nearby lift, in particular to small conjugates of any member.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing
open scoped Topology

variable {O E k n G u : Type} [CommRing O] [IsLocalRing O] [TopologicalSpace O]
    [NontriviallyNormedField E] [Field k] [Fintype n] [DecidableEq n]
    [Group G] [TopologicalSpace G] [Fintype u]

def Lifts (β : G →* GL n k) (j : k →+* ResidueField O) (ψ : G →* Oˣ) (ρ : G →* GL n O) : Prop :=
  Continuous ρ ∧ GeneralLinearGroup.det.comp ρ = ψ ∧
    (GeneralLinearGroup.map (residue O)).comp ρ = (GeneralLinearGroup.map j).comp β

def entries (incl : O →+* E) (T : Finset G) (ρ : G →* GL n O) : Coord T n → E :=
  fun i => incl (matEntry ρ i)

structure EntryParameters (incl : O →+* E) (β : G →* GL n k) (j : k →+* ResidueField O)
    (ψ : G →* Oˣ) (T : Finset G) (u : Type) [Fintype u] (ρ₀ : G →* GL n O) where
  pick : u ↪ Coord T n
  χ : (u → E) → Coord T n → E
  lift : Lifts β j ψ ρ₀
  analytic : AnalyticAt E χ (entries incl T ρ₀ ∘ pick)
  center : χ (entries incl T ρ₀ ∘ pick) = entries incl T ρ₀
  forward : ∀ᶠ y in 𝓝 (entries incl T ρ₀ ∘ pick), χ y ∘ pick = y ∧
    ∃ ρ : G →* GL n O, Lifts β j ψ ρ ∧ entries incl T ρ = χ y
  inverse : ∀ᶠ z in 𝓝 (entries incl T ρ₀),
    (∃ ρ : G →* GL n O, Lifts β j ψ ρ ∧ entries incl T ρ = z) → χ (z ∘ pick) = z

end NewProof.Framed
