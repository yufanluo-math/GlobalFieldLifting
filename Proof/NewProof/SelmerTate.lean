module

public import NewProof.SelmerCharacters
public import NewProof.SelmerLocal
public import NewProof.SelmerDrop

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Tate duality in the two coordinates of a tame prime

Of the two input pairing facts, perfection and vanishing of the
unramified cup product, only injectivity of the dual map is needed.
Exact annihilation of the unramified subgroups follows by counting
characters. Functoriality is used only along the new inertia line.
-/
noncomputable section
namespace NewProof.Selmer
variable {R A T D H : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  [AddCommGroup H] [Module R H]

theorem unram_annihilator [Finite T] (e : D ≃ T)
    (P : (D × D) →+ (T × T) →+ RationalCircle)
    (inj : Function.Injective P) (cup : ∀ d t, P (d,0) (t,0) = 0)
    (y : D × D) : (∀ t, P y (t,0) = 0) ↔ y.2 = 0 := by
  let f : D × D → T →+ RationalCircle := fun z => (P z).comp (AddMonoidHom.inr T T)
  have test (x y : D × D) (h : ∀ t, P x (t,0) = P y (t,0)) (hf : f x = f y) : x = y := by
    apply inj
    ext t
    obtain ⟨a,b⟩ := t
    have eq : P x (0,b) = P y (0,b) := DFunLike.congr_fun hf b
    rw [show (a,b) = ((a,0)+(0,b) : T × T) by simp,map_add,map_add,h,eq]
  obtain ⟨j⟩ := char_embedding T
  have inc : Function.Injective (fun d : D => e.symm (j (f (d,0)))) := by
    intro a b h
    have hh := test (a,0) (b,0) (fun t => (cup a t).trans (cup b t).symm)
      (j.injective (e.symm.injective h))
    exact congrArg Prod.fst hh
  have : Finite D := Finite.of_equiv T e.symm
  obtain ⟨d,hd⟩ := Finite.surjective_of_injective inc (e.symm (j (f y)))
  constructor
  · intro h
    have eq := test (d,0) y (fun t => (cup d t).trans (h t).symm) (j.injective (e.symm.injective hd))
    exact congrArg Prod.snd eq.symm
  · intro h t
    obtain ⟨a,b⟩ := y
    change b = 0 at h
    rw [h,cup]

/-- The local Tate maps at a prime with trivial action on both
coefficient modules through the required width. -/
structure TamePairing (root : A →ₗ[R] T) (beta : D →ₗ[R] A) where
  tate : Pairing R (T × T) (D × D) RationalCircle
  scalar : A × A →+ A × A →+ RationalCircle
  injective : Function.Injective tate.pair.flip
  scalar_injective : Function.Injective scalar
  cup : ∀ d t, tate.pair (t,0) (d,0) = 0
  natural : ∀ y a b, scalar (beta y,0) (a,b) = tate.pair (root a,root b) (y,0)

variable {root : A →ₗ[R] T} {beta : D →ₗ[R] A}

/-- The local condition imposed on the primal group at the extra prime. -/
def atTame (alpha : T →ₗ[R] A) (root : A →ₗ[R] T) : Submodule R (T × T) :=
  alpha.ker.prod root.range

namespace TamePairing

variable (P : TamePairing root beta) (alpha : T →ₗ[R] A)
  (f : H →ₗ[R] D × D) (keep : Submodule R H)

def first : H →+ T →+ RationalCircle :=
  ((P.tate.pair.comp (AddMonoidHom.inl T T)).flip).comp f.toAddMonoidHom

def second : H →+ T →+ RationalCircle :=
  ((P.tate.pair.comp (AddMonoidHom.inr T T)).flip).comp f.toAddMonoidHom

lemma on_sum (y : H) (a b : T) : P.tate.pair (a,b) (f y) = P.first f y a + P.second f y b := by
  rw [show (a,b) = ((a,0)+(0,b) : T × T) by simp,map_add]
  rfl

lemma condition (y : H) : f y ∈ perp P.tate (atTame alpha root) ↔
    (∀ t, alpha t = 0 → P.first f y t = 0) ∧ (∀ a, P.second f y (root a) = 0) := by
  constructor
  · intro h
    exact ⟨fun t ht => h (t,0) ⟨ht,root.range.zero_mem⟩,
      fun a => h (0,root a) ⟨alpha.ker.zero_mem,⟨a,rfl⟩⟩⟩
  · rintro ⟨h,h'⟩ ⟨t,z⟩ ⟨ht,hz⟩
    change ∃ a, root a = z at hz
    obtain ⟨a,rfl⟩ := hz
    rw [on_sum,h t ht,h',add_zero]

def tests [Finite T] (e : D ≃ T) (split : A →ₗ[R] T)
    (right : ∀ a, alpha (split a) = a) : LocalTests R A T H RationalCircle where
  retained := keep
  old := keep ⊓ ((LinearMap.snd R D D).comp f).ker
  fresh := keep ⊓ (perp P.tate (atTame alpha root)).comap f
  alpha := alpha
  root := root
  split := split
  rightInverse := right
  frob := P.first f
  inertia := P.second f
  balanced r y t := by
    change P.tate.pair (t,0) (f (r • y)) = P.tate.pair (r • t,0) (f y)
    rw [map_smul,P.tate.balanced,Prod.smul_mk,smul_zero]
  old_iff y := and_congr_right' (unram_annihilator e _ P.injective P.cup (f y)).symm
  fresh_iff y := and_congr_right' (P.condition alpha f y)
  eval := beta.comp ((LinearMap.fst R D D).comp f)
  scalarPair := P.scalar
  scalar_non_degenerate := P.scalar_injective
  along_root := by
    intro y hy a b
    have hy' : (f y).2 = 0 := hy.2
    change P.scalar (beta (f y).1,0) (a,b) = _
    rw [P.natural,← hy',Prod.mk.eta, P.on_sum]

#print axioms tests
end TamePairing
end NewProof.Selmer
