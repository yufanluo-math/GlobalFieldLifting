module

public import NewProof.DiagonalTarget
public import NewProof.MixedTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Local centers at a finite height. Each prime has one actual
decomposition subgroup, and the marked ones keep the specified
prolongations. A predicate F on centers records additional local data. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}


abbrev Criterion (X : Sites G P B) (ι R : Type) [Fintype ι] [DecidableEq ι] [CommRing R] :=
  ∀ b : B, (X.decomp b →* GL ι R) → Prop

variable {F : Criterion X ι R}

def MarkedAt (X : Sites G P B) (b : B) (I : Ideal R) (mark : ι → B) (z : Rˣ)
    (U : X.decomp b →* GL ι R) : Prop :=
  ∀ i, X.prime b = X.prime (mark i) → b = mark i ∧ DiagonalTarget X b I i z U

def Centers (X : Sites G P B) (S : Finset P) (A : G →* GL ι (trunc I m)) (δ : G →* Rˣ)
    (mark : ι → B) (z : Rˣ) (F : Criterion X ι R) : Prop :=
  ∀ v ∈ S, ∃ b, X.prime b = v ∧ ∃ U : X.decomp b →* GL ι R,
    LocalLift (X.decomp b) A δ U ∧ MarkedAt X b I mark z U ∧ F b U

structure Selection (X : Sites G P B) (S : Finset P) (A : G →* GL ι (trunc I m))
    (δ : G →* Rˣ) (mark : ι → B) (z : Rˣ) (F : Criterion X ι R) where
  atPrime : S → B
  at_eq : ∀ v : S, X.prime (atPrime v) = v.val
  rep : ∀ v : S, X.decomp (atPrime v) →* GL ι R
  lifts : ∀ v, LocalLift (X.decomp (atPrime v)) A δ (rep v)
  diag : ∀ v, MarkedAt X (atPrime v) I mark z (rep v)
  tag : ∀ v, F (atPrime v) (rep v)

omit [DecidableEq P] in
theorem Centers.select (H : Centers X S A δ mark z F) :
    Nonempty (Selection X S A δ mark z F) := by
  choose f e U hu using fun v : S => H v.val v.property
  exact ⟨⟨f,e,U,fun v => (hu v).1,fun v => (hu v).2.1,fun v => (hu v).2.2⟩⟩

namespace Selection
variable (D : Selection X S A δ mark z F)

omit [DecidableEq P] in
theorem distinct : X.Distinct D.atPrime :=
  fun i j eq => Subtype.ext ((D.at_eq i).symm.trans (eq.trans (D.at_eq j)))

theorem support : univ.image (X.prime ∘ D.atPrime) = S := by
  ext v
  rw [mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    rw [Function.comp_apply,D.at_eq]; exact u.property
  · intro hv
    exact ⟨⟨v,hv⟩,mem_univ _,D.at_eq _⟩

omit [DecidableEq P] in
theorem at_mark (i : ι) (hi : X.prime (mark i) ∈ S) :
    D.atPrime ⟨X.prime (mark i),hi⟩ = mark i :=
  (D.diag _ i (D.at_eq _)).1

omit [DecidableEq P] in
theorem diag_of_eq (v : S) (i : ι) (he : D.atPrime v = mark i) :
    DiagonalTarget X (D.atPrime v) I i z (D.rep v) :=
  (D.diag v i (congrArg X.prime he)).2

end Selection

/-- A marked modification leaves inertia unchanged and multiplies Frobenius
in a basis of the original lift by an allowed diagonal multiplier. -/
def DiagonalChange (X : Sites G P B) (b : B) (I : Ideal R) (a : ℕ) (i : ι)
    (z : Rˣ) (U V : X.decomp b →* GL ι R) : Prop :=
  ∃ C ∈ principal (ι:=ι) I 1,
    U (localTame X b) = C * Trunc.pivot i z * C⁻¹ ∧
    (∀ g, ∃ d, (C⁻¹ * U g * C).val = diagonal d) ∧
    (∀ g : X.decomp b, (g : G) ∈ X.inertia b → V g = U g) ∧
    ∃ D ∈ gamma (ι:=ι) I a, (∃ d, D.val = diagonal d) ∧
      V (localFrob X b) = C * D * C⁻¹ * U (localFrob X b)

/-- The exact old-prime conclusion needed for the next step. -/
def Retains (X : Sites G P B) (b : B) (U : X.decomp b →* GL ι R)
    (A₀ : G →* GL ι (trunc I n)) (δ : G →* Rˣ) (a : ℕ) (mark : ι → B) (z : Rˣ) :=
  ∃ V : X.decomp b →* GL ι R, OldTarget X b A₀ δ a V ∧
    (∀ i, b = mark i → DiagonalTarget X b I i z V) ∧
    (∀ i, b = mark i → DiagonalChange X b I a i z U V) ∧
    (b ∉ Set.range mark → V = U)

#print axioms Centers.select
end NewProof.Mixed
end
