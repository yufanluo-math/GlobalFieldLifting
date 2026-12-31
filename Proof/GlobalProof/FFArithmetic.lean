module

public import GlobalProof.FFArEuler
public import GlobalProof.FFArUnramified

@[expose] public section


/-!
# Arithmetic input for the finite descent over function fields

The theorem below supplies the very same generic Selmer laws used in
the number-field proof. We use arithmetic duality only at nonempty
supports. No p-adic or archimedean local term appears.
-/
noncomputable section
namespace GlobalProof
open NewProof NewProof.Selmer NewProof.Selmer.Standard
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 88000

variable {Γ P R : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {L : P → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] {p : ℕ} [Fact p.Prime] [CommRing R]
  {Y : Places Γ L} {u : Γ →* ℤ_[p]ˣ}
  {inv : ∀ v, Γ → (L v → L v → RationalCircle) → RationalCircle}
  {S S₀ : Finset P}

local notation "loc[" S "," f "]" => place Y S f
local notation "hc[" S "," f "]" => Standard.continuous Y S f

theorem FFTheorems.tateData (A : FFTheorems Y u R inv) (π : R) (req : S.Nonempty)
    (f : P → Γ) (χ : Y.group S →* ℤ_[p]ˣ)
    (hχ : χ.comp (Y.proj S) = u)
    (T D : Action R (Y.group S)) (j : ℕ) (e : FiniteDual T D χ j) :
    Nonempty (Tate loc[S,f] hc[S,f] T D π j e.e (fun v => inv v (f v))) := by
  choose t hp formula using fun v : S =>
    (A.tate v (f v)).pairing (localDual e (loc[S,f] v) (hc[S,f] v) _ (ff_twist_eq f hχ v))
  refine ⟨⟨t,formula,hp,?_,?_⟩⟩
  · exact A.greenberg_wiles req f χ hχ T D j e t formula
  · intro n _ _ Q hQ E hE
    exact Classical.choice (toMatrix loc[S,f] hc[S,f] T D (fun v => inv v (f v))
      e t formula (A.compact S req f χ hχ) Q hQ E hE)

def FFTheorems.laws (A : FFTheorems Y u R inv) (I : FFInertia Y u)
    (hne : S₀.Nonempty) (π : R) : Standard.Laws Y S₀ u π where
  finite S sub T j fin kill := (A.finite S (hne.mono sub) T j fin kill).1
  inv := inv
  tate _ sub f χ hχ T D j e := Classical.choice (A.tateData π (hne.mono sub) f χ hχ T D j e)
  unramified _ sub f χ hχ T D j e v _ := by
    let t := Classical.choice (A.tateData π (hne.mono sub) f χ hχ T D j e)
    exact I.unram_pair f T D e hχ v (A.tate v (f v)) (t.t v) (t.cup v)

/-- For every nonempty initial support the finite-module inputs imply the
Selmer laws at every larger support. -/
theorem FFArithmetic.laws (A : FFArithmetic Y u R) (hne : S₀.Nonempty) (π : R) :
    Nonempty (Standard.Laws Y S₀ u π) := by
  obtain ⟨I,inv,A⟩ := A
  exact ⟨A.laws I hne π⟩

#print axioms FFTheorems.tateData
#print axioms FFTheorems.laws
#print axioms FFArithmetic.laws
#check FFArithmetic.laws
end GlobalProof
end
