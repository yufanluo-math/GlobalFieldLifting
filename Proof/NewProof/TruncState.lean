module

public import NewProof.ShapeSpecialize
public import NewProof.DetAdvance
public import NewProof.MixedLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Data for Proposition 6.2. The external coordinate ε can contain the
entire initial finite determinant and the order-pʳ cyclotomic character.
The quotient σ only needs the residual and cyclotomic fields. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]


structure Base (X : Sites G P B) (σ : G →* Γ) (ρ : G →* GL ι k) (ε : G →* E) (p r h : ℕ) where
  init : Finset P
  two : 2 ≤ h
  cap : h ≤ p^r
  pos : 1 ≤ r
  surj : Function.Surjective σ
  small : ρ.ker ⊓ ε.ker ≤ σ.ker
  large : σ.ker ≤ ρ.ker
  residual : IsLocallyConstant (ρ : G → GL ι k)
  ext : IsLocallyConstant (ε : G → E)
  ram : X.Supported init ρ
  ext_ram : X.Supported init ε
  frame : ∀ z ∈ init, ∃ b, X.prime b = z
  norm : P → ℕ
  tame : ∀ b, X.prime b ∉ init → PrimeData X b p (norm (X.prime b))
  unity : ∀ b, X.prime b ∉ init → X.Split (ρ.ker ⊓ ε.ker) b →
    ∃ n, norm (X.prime b) = 1 + p^r*n

variable (W : Base X σ ρ ε p r h) [Fintype D] [DecidableEq D]

omit [DecidableEq P] [Fact p.Prime] [CharP k p] in
theorem Base.hh (W : Base X σ ρ ε p r h) : 1 ≤ h := (by decide : 1 ≤ 2).trans W.two

def delta (hh : 1 ≤ h) (hr : h ≤ p^r) (g : G) (ρ : G →* GL ι k)
    (θ : G →* Vec D (p^r)) : (Alg D k h)ˣ :=
  GeneralLinearGroup.det (conGL D h (ρ g)) * torus D k hh hr (θ g)

/-- A target is given in the basis where its reduction agrees exactly
with the global representation. C records how to recover the prescribed
basis, so the old and the marked targets are never changed silently. -/
structure Target (W : Base X σ ρ ε p r h) (θ : G →* Vec D (p^r)) (b : B)
    (u : Shape D ι k h) (V : X.decomp b →* GL ι (Alg D k h)) : Prop where
  lc : IsLocallyConstant (V : X.decomp b → GL ι (Alg D k h))
  det : ∀ g : X.decomp b, GeneralLinearGroup.det (V g) = delta W.hh W.cap g.val ρ θ
  old : X.prime b ∈ W.init → X.Split θ.ker b ∧
    ∃ C ∈ principal (ι := ι) (aug D k h) 1, ∀ x : X.decomp b,
      V x = C * conGL D h (ρ x) * C⁻¹
  fresh : ∀ e : X.prime b ∉ W.init, X.Split (ρ.ker ⊓ ε.ker) b ∧
    (W.tame b e).tame.W ≤ V.ker ∧ V (localFrob X b) = 1 ∧ θ (X.φ b) = 1 ∧
    θ (X.τ b) = u.value (p^r) ∧
    ∃ C ∈ principal (ι := ι) (aug D k h) 1,
      V (localTame X b) = C * u.inertia W.hh * C⁻¹

variable [Fintype L]

structure State (W : Base X σ ρ ε p r h) (D : Type) [Fintype D] [DecidableEq D]
    (t : L → B) (j : ℕ) where
  lb : 2 ≤ j
  le : j ≤ h
  dist : X.Distinct t
  old : W.init ⊆ places X t
  A : G →* GL ι (Alg D k j)
  θ : G →* Vec D (p^r)
  lc : IsLocallyConstant (A : G → GL ι (Alg D k j))
  ct : IsLocallyConstant (θ : G → Vec D (p^r))
  supp : X.Supported (places X t) A
  supt : X.Supported (places X t) θ
  residual : ∀ g, resGL (le_trans (by decide : 1 ≤ 2) lb) (A g) = ρ g
  det : ∀ g, GeneralLinearGroup.det (A g) =
    delta (le_trans (by decide : 1 ≤ 2) lb) (le.trans W.cap) g ρ θ
  label : L → Shape D ι k h
  localRep : ∀ i, X.decomp (t i) →* GL ι (Alg D k h)
  target : ∀ i, Target W θ (t i) (label i) (localRep i)
  agree : ∀ i (g : X.decomp (t i)), redGL le (localRep i g) = A g
  marks : ∃ f : D × Kind ι k → L, Function.Injective f ∧
    ∀ z, X.prime (t (f z)) ∉ W.init ∧ label (f z) = .marked z.1 z.2

def Reached (W : Base X σ ρ ε p r h) (D : Type) [Fintype D] [DecidableEq D] (j : ℕ) :=
  ∃ (L : Type) (_ : Fintype L) (t : L → B), Nonempty (State W D t j)

#print axioms State
end NewProof.Trunc
end
