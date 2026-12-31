module

public import NewProof.SelmerDualityLaw
public import NewProof.SelmerRamification

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Number-field duality laws on the ramification quotients

Use a single invariant map for each local group and choice of
embedding. All other data concern one arbitrary finite module at
one allowed support.
-/
noncomputable section
namespace NewProof.Selmer.Standard
set_option maxRecDepth 8500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 55000
variable {R Γ Place : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {L : Place → Type} [∀ v, Group (L v)]
  [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {p : ℕ} [Fact p.Prime] (X : Places Γ L)
  (S : Finset Place) (f : Place → Γ)

abbrev place (v : S) : L v →* X.group S := X.localMap S v (f v)
omit [∀ v, IsTopologicalGroup (L v)] in
lemma continuous (v : S) : Continuous (place X S f v) := X.local_cont S v (f v)

structure Laws (S₀ : Finset Place) (u : Γ →* ℤ_[p]ˣ) (π : R) where
  finite : ∀ S : Finset Place, S₀ ⊆ S → ∀ (T : Action R (X.group S)) (j : ℕ),
    Finite T.M → (∀ x : T.M, p^j • x = 0) → Finite T.H1
  inv : ∀ v, Γ → (L v → L v → RationalCircle) → RationalCircle
  tate : ∀ S : Finset Place, S₀ ⊆ S → ∀ (f : Place → Γ)
    (ε : X.group S →* ℤ_[p]ˣ), ε.comp (X.proj S) = u →
    ∀ (T D : Action R (X.group S)) (j : ℕ) (e : FiniteDual T D ε j),
    Tate (L := fun v : S => L v) (place X S f) (continuous X S f)
      T D π j e.e (fun v => inv v (f v))
  unramified : ∀ S : Finset Place, ∀ h : S₀ ⊆ S, ∀ (f : Place → Γ)
    (ε : X.group S →* ℤ_[p]ˣ) (hu : ε.comp (X.proj S) = u)
    (T D : Action R (X.group S)) (j : ℕ) (e : FiniteDual T D ε j)
    (v : S), v.val ∉ S₀ →
    UnramifiedCup (T := T.restrict (place X S f v) (continuous X S f v))
      (D := D.restrict (place X S f v) (continuous X S f v)) (X.inertia v)
      ((tate S h f ε hu T D j e).t v)

#print axioms Laws
end NewProof.Selmer.Standard
