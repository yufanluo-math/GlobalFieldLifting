module

public import GlobalProof.Inertia
public import GlobalProof.CompactGalois
public import NewProof.LocalTransport
public import NewProof.SelmerRamification
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

@[expose] public section


/-!
# Primes of the complete curve and their prolongations

We use the stabilizer of a valuation ring of the algebraic closure.
All prolongations occur among the indices of Sites.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof IsLocalRing
variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)

def norm (v : FinPrime K) : ℕ := Nat.card (ResidueField v.val)

structure Point (K : Type) [Field K] where
  v : FinPrime K
  w : ValuationSubring (AlgebraicClosure K)
  liesOver : w.comap (algebraMap K (AlgebraicClosure K)) = v.val

def base (v : FinPrime K) : Point K :=
  ⟨v, Classical.choose (exists_prolongation v), Classical.choose_spec (exists_prolongation v)⟩

abbrev D (a : Point K) := a.w.decompositionSubgroup K
abbrev I (a : Point K) := a.w.inertiaSubgroup K
abbrev imageI (a : Point K) := (I a).map (D a).subtype

theorem I_normal (a : Point K) : (I a).Normal := by
  unfold I ValuationSubring.inertiaSubgroup
  infer_instance

theorem imageI_iff (a : Point K) (x : D a) : x.val ∈ imageI a ↔ x ∈ I a := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact (show y = x from Subtype.ext h) ▸ hy
  exact fun h => ⟨x,h,rfl⟩

abbrev localGroup (v : FinPrime K) := ↥(D (base v))

def places (K : Type) [Field K] : Selmer.Places Gal(AlgebraicClosure K/K)
    (localGroup (K := K)) where
  loc v := (D (base v)).subtype
  continuous _ := continuous_subtype_val
  inertia v := I (base v)

def ArithmeticFrobenius (a : Point K) (x : D a) : Prop :=
  ∀ r : ResidueField a.w, x • r = r ^ norm a.v

/-- Standard local structure in the finite quotient form of the tame
presentation. τ is oriented compatibly with the local invariant formula. -/
structure Frame (K : Type) [Field K] where
  finite : ∀ v : FinPrime K, Finite (ResidueField v.val)
  φ : ∀ a : Point K, D a
  τ : ∀ a : Point K, D a
  mem : ∀ a, τ a ∈ I a
  frobenius : ∀ a, ArithmeticFrobenius a (φ a)
  degree : ∀ a, Local.Unramified (I a) (φ a)
  tame : ∀ a, Local.Presentation (I a) (φ a) (τ a) (norm a.v)
  wildNormal : ∀ a, (tame a).W.Normal

abbrev Branch (K : Type) [Field K] := Point K × ℤ

namespace Frame
variable (M : Frame K)

def shiftFrob (a : Point K) (z : ℤ) : D a := M.φ a * M.τ a ^ z

def sites : Sites Γ (FinPrime K) (Branch K) where
  prime b := b.1.v
  decomp b := D b.1
  inertia b := imageI b.1
  φ b := M.shiftFrob b.1 b.2
  τ b := M.τ b.1
  ile := by
    rintro b _ ⟨x,_,rfl⟩
    exact x.property
  φmem b := (M.shiftFrob b.1 b.2).property
  τmem b := ⟨_,M.mem b.1,rfl⟩
  shift b z := (b.1,b.2+z)
  shift_prime _ _ := rfl
  shift_decomp _ _ := rfl
  shift_inertia _ _ := rfl
  shift_φ b z := by simp only [shiftFrob, zpow_add, ← mul_assoc]; rfl
  shift_τ _ _ := rfl

theorem cover : Function.Surjective M.sites.prime :=
  fun v => ⟨(base v,0), rfl⟩

include M in
theorem norm_gt (v : FinPrime K) : 1 < norm v := by
  let := M.finite v
  let := Fintype.ofFinite (ResidueField v.val)
  unfold norm
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

variable {p : ℕ} [Fact p.Prime]
include M in
theorem coprime (v : FinPrime K) (hp : ringChar K ≠ 0) (hne : ringChar K ≠ p) :
    p.Coprime (norm v) := by
  let k := ResidueField v.val
  let : Finite k := M.finite v
  let : Fintype k := Fintype.ofFinite _
  obtain ⟨n,hq,h⟩ := FiniteField.card k (ringChar k)
  have hv : p ≠ ringChar k := fun e => hne ((residueChar_eq hp v).symm.trans e.symm)
  change p.Coprime (Nat.card k)
  rw [Nat.card_eq_fintype_card,h]
  exact (Nat.coprime_primes (Fact.out : p.Prime) hq |>.mpr hv).pow_right _

theorem support_iff {E : Type} [Group E] {S : Finset (FinPrime K)} {A : Γ →* E} :
    M.sites.Supported S A ↔ ∀ v ∉ S, GlobalProof.Unramified A v := by
  constructor
  · intro h v hv w hw g hg
    exact h (⟨v,w,hw⟩,0) hv g.val ⟨g,hg,rfl⟩
  rintro h b hv _ ⟨g,hg,rfl⟩
  exact h b.1.v hv b.1.w b.1.liesOver g hg

end Frame
#print axioms Frame.support_iff
#print axioms Frame.coprime
end GlobalProof.FF
end
