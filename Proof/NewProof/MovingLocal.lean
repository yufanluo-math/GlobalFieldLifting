module

public import NewProof.MovingProduct
public import NewProof.Chebotarev
public import NewProof.BrauerNorm

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
The local coordinates used for the one-prime construction. Arithmetic
inputs have separate types. All group and cocycle data below live on G,
and support is tested on inertia at every prolongation.
-/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
local notation "A" => ZMod m
local notation "U" => Row Γ A

/-- The local group at a split auxiliary prime acts trivially.
We retain cochains on that group, so computations can be read off
before passing to cohomology. -/
structure LocalHom (X : Sites G P B) (r : B) (M : Type) [AddCommGroup M] where
  val : X.decomp r → M
  lc : IsLocallyConstant val
  add : ∀ g h, val (g*h) = val g + val h

def atFrob (X : Sites G P B) (r : B) : X.decomp r := ⟨X.φ r,X.φmem r⟩
def atInertia (X : Sites G P B) (r : B) : X.decomp r := ⟨X.τ r,X.ile r (X.τmem r)⟩

/-- Normalization on the local split quotient, obtained from the
unramified and tame characters. -/
structure Coordinates (X : Sites G P B) (r : B) (m : ℕ) where
  un : LocalHom X r (ZMod m)
  ra : LocalHom X r (ZMod m)
  un_φ : un.val (atFrob X r) = 1
  un_τ : un.val (atInertia X r) = 0
  ra_φ : ra.val (atFrob X r) = 0
  ra_τ : ra.val (atInertia X r) = 1

variable {r : B}
def Coordinates.localMap (c : Coordinates X r m) (u v : U) : LocalHom X r U where
  val g := c.un.val g • u + c.ra.val g • v
  lc := lc_pair c.un.lc c.ra.lc (fun a b => a • u + b • v)
  add g h := by rw [c.un.add,c.ra.add,add_smul,add_smul]; abel

omit [Group Γ] in
@[simp] theorem Coordinates.frob (c : Coordinates X r m) (u v : U) :
    (c.localMap u v).val (atFrob X r) = u := by simp [localMap,c.un_φ,c.ra_φ]
omit [Group Γ] in
@[simp] theorem Coordinates.inertia (c : Coordinates X r m) (u v : U) :
    (c.localMap u v).val (atInertia X r) = v := by simp [localMap,c.un_τ,c.ra_τ]

def Unram {M : Type} [Zero M] (X : Sites G P B) (S : Finset P) (f : G → M) : Prop :=
  ∀ t, X.prime t ∉ S → ∀ u ∈ X.inertia t, f u = 0

def LocallyTrivial (X : Sites G P B) (σ : G →* Γ) (S : Finset P)
    (d : G → Row Γ A) : Prop :=
  ∀ r, X.prime r ∈ S → ∃ w : Row Γ A, ∀ g ∈ X.decomp r, d g = reg (σ g) w - w

def DualTests (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ) (S : Finset P) :=
  {ψ : G → Covectors Γ A // DualCrossed σ χ ψ ∧ Unram X S ψ}

/-- Finiteness of H¹(G_{K,S},Uᴰ), expressed using representatives.
Only evaluations on ker σ will be used. -/
def FiniteH1 (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ) (S : Finset P) : Prop :=
  ∃ c : Finset (DualTests X σ χ S), ∀ ψ : DualTests X σ χ S, ∃ ξ ∈ c, ∃ w : Covectors Γ A,
    ∀ g, ψ.val g = ξ.val g + (dualReg χ (σ g) w - w)

theorem agree_on_kernel {T : Finset P} (ψ ξ : DualTests X σ χ T)
    {w : Covectors Γ A} (h : ∀ g, ψ.val g = ξ.val g + (dualReg χ (σ g) w - w))
    (g : G) (hg : σ g = 1) : ψ.val g = ξ.val g := by
  have eq : dualReg χ 1 w = w := by
    apply LinearMap.ext
    intro x
    simp [dualReg]
  rw [h,hg,eq,sub_self,add_zero]

/-- The coordinate version of the mixed terms in the local cup pairing.
The square of a ramified character is needed only at exponent p.
For p = 2 that clause is used only when μ₄ is in the splitting field. -/
structure SplitPairing (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ)
    (p : ℕ) (S : Finset P) where
  coords : ∀ r, X.prime r ∉ S → X.Split σ.ker r → Coordinates X r m
  inv : ∀ r, LocalHom X r U → (G → Covectors Γ A) → A
  mixed : ∀ r, X.prime r ∉ S → X.Split σ.ker r →
    ∀ (c : LocalHom X r U) (ψ : G → Covectors Γ A), DualCrossed σ χ ψ →
      (m = p ∨ c.val (atInertia X r) = 0 ∨ ψ (X.τ r) = 0) →
      inv r c ψ = ψ (X.τ r) (c.val (atFrob X r)) - ψ (X.φ r) (c.val (atInertia X r))

variable [DecidableEq P] {S : Finset P}

/-- The precise part of the middle exactness of Česnavičius 6.2 (6.2.1)
used here. Zero conditions on S and the family T, and the unramified
condition at r. Local classes at S are prescribed to be zero. The dual
Selmer condition is unramified at r and unrestricted at S and T.
At the split primes, local coboundaries vanish. -/
def SplitExactness (pair : SplitPairing X σ χ p S) : Prop :=
  ∀ (I : Type) [Fintype I] (T : I → B) (r : B), X.Distinct T → X.Avoids T S →
    (∀ i, X.Split σ.ker (T i)) → X.prime r ∉ S ∪ univ.image (X.prime ∘ T) →
    X.Split σ.ker r →
    ∀ (f : ∀ i, LocalHom X (T i) U) (a : LocalHom X r U),
    (∀ ψ : DualTests X σ χ (S ∪ univ.image (X.prime ∘ T)),
      (∑ i, pair.inv (T i) (f i) ψ.val) + pair.inv r a ψ.val = 0) →
    ∃ d : G → U, Crossed σ d ∧ LocallyTrivial X σ S d ∧
      Unram X (insert (X.prime r) (S ∪ univ.image (X.prime ∘ T))) d ∧
      (∀ i, ∀ x : X.decomp (T i), d x = (f i).val x) ∧
      ∀ t : X.decomp r, (t : G) ∈ X.inertia r → d t = a.val t

/-- Arithmetic data at a fixed support. The dual and Brauer inputs
are stated separately so their origins and applications are visible. -/
structure Arithmetic (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ) (p : ℕ) (S : Finset P) where
  surj : Function.Surjective σ
  cont : IsLocallyConstant (σ : G → Γ)
  support : X.Supported S σ
  cover : Function.Surjective X.prime
  cheb : Chebotarev X
  frob : ∀ r, X.prime r ∉ S → σ (X.φ r) = 1 → X.Split σ.ker r
  tame : ∀ r, X.prime r ∉ S → X.Split σ.ker r → ∃ q : ℕ, (∃ a, q = 1 + m*a) ∧ TameRelation X p r q
  brauer : BrauerInput X (χ.comp σ) S
  finite : ∀ T, S ⊆ T → FiniteH1 X σ χ T
  pair : SplitPairing X σ χ p S
  exact : SplitExactness pair

#print axioms agree_on_kernel
end NewProof.Moving
end
