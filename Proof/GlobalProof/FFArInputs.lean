module

public import NewProof.SelmerScalarTate
public import NewProof.SelmerCompactMatrix
public import NewProof.SelmerCompactExact

@[expose] public section


/-!
# The finite-module inputs in the function-field case

The local maps are those defining the ramification quotient. An index in
the support is an actual prime of the curve. The local groups are absolute
Galois groups of local fields with residue characteristic different from p.
Every use of global duality requires a nonempty support, so the complement
of the support is affine.

The inputs have no lift, congruence-image, Selmer order, or deformation
claims. We keep the local invariant map as an explicit common choice for
the Tate and compact pairings, allowing conjugation of the local maps.
-/

noncomputable section
namespace GlobalProof
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxRecDepth 8500
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 68000

section
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (T : Action R G) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : G × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩

/-- Vanishing in ordinary degree three, expressed on cochains.
This says nothing about compactly supported degree three. -/
def FFH3Zero : Prop :=
  ∀ z : C3 G T.M, closed3 T z → ∃ x : C2 G T.M, dTwo R G T.M T.act ht x = z

end

variable {Γ P : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {L : P → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] {p : ℕ} [Fact p.Prime]
  (Y : Places Γ L) (u : Γ →* ℤ_[p]ˣ)

/-- Arithmetic of the unramified quotient, common to all coefficient rings. -/
structure FFInertia : Prop where
  compact : ∀ v, CompactSpace (L v)
  normal : ∀ v, (Y.inertia v).Normal
  frobenius : ∀ v, ∃ φ, NewProof.Local.Unramified (Y.inertia v) φ
  continuous : Continuous u
  unramified : ∀ v, Y.inertia v ≤ (u.comp (Y.loc v)).ker

local notation "loc[" S "," f "]" => place Y S f
local notation "hc[" S "," f "]" => Standard.continuous Y S f

/-- Arithmetic duality for finite p-primary modules. R acts on the
finite modules, and the dual is the actual finite Cartier dual. -/
structure FFTheorems (R : Type) [CommRing R]
    (inv : ∀ v, Γ → (L v → L v → RationalCircle) → RationalCircle) : Prop where
  /-- Milne, Arithmetic Duality Theorems I.4.15. -/
  finite : ∀ S : Finset P, S.Nonempty →
    ∀ (T : Action R (Y.group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Finite T.H1 ∧ Finite T.H2
  /-- Milne I.2.9. The residue characteristic differs from p at every prime. -/
  localEuler : ∀ (v : P) (T : Action R (L v)) (j : ℕ),
    Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  /-- Milne I.5.1 and I.5.2(a). The global multiplicative Euler characteristic is one. -/
  globalEuler : ∀ S : Finset P, S.Nonempty →
    ∀ (T : Action R (Y.group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  /-- The local invariant kills scalar coboundaries. Local Tate duality, Milne I, Corollary 2.3. -/
  tate : ∀ v g, LocalTate (L v) R (u.comp (Y.loc v)) (inv v g)
  /-- Lim, Poitou–Tate duality over extensions of global fields, Th. 4.2.6
  in degree two, with the transpose identity of the local boundary. -/
  compact : ∀ S : Finset P, S.Nonempty →
    ∀ (f : P → Γ) (χ : Y.group S →* ℤ_[p]ˣ), χ.comp (Y.proj S) = u →
    CompactTheorem loc[S,f] hc[S,f] (fun v => inv v (f v)) R χ
  /-- Lim, Th. 4.2.6 in degree three. -/
  compactThree : ∀ S : Finset P, S.Nonempty →
    ∀ (f : P → Γ) (χ : Y.group S →* ℤ_[p]ˣ), χ.comp (Y.proj S) = u →
    ∀ (T D : Action R (Y.group S)) (j : ℕ), FiniteDual T D χ j →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : Y.group S × T.M => T.act x.1 x.2)),
      Nonempty (compactH3 loc[S,f] hc[S,f] T ht ≃+ Char D.H0)
  /-- Milne I.4.10(c), with no real primes. -/
  high : ∀ S : Finset P, S.Nonempty →
    ∀ (T : Action R (Y.group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : Y.group S × T.M => T.act x.1 x.2)), FFH3Zero T ht

/-- The arithmetic assumptions used for the function-field Selmer calculation. -/
def FFArithmetic (R : Type) [CommRing R] : Prop :=
  FFInertia Y u ∧ ∃ inv, FFTheorems Y u R inv

#print axioms FFArithmetic
end GlobalProof
end
