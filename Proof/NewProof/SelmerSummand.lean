module

public import NewProof.SelmerLocalDuality

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar duality furnished by a direct summand

Tate duality on a trivialized coefficient module and functoriality
for a single idempotent supply the entire scalar pairing. This
avoids an additional choice of scalar pairing or a sign convention
for the two tame coordinates.
-/

noncomputable section
namespace NewProof.Selmer

variable {R A T D X Y : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

structure SplitPair (i : A →ₗ[R] T) (β : D →ₗ[R] A) where
  r : T →ₗ[R] A
  d : A →ₗ[R] D
  ri : ∀ a, r (i a) = a
  bd : ∀ a, β (d a) = a

namespace SplitPair
variable {i : A →ₗ[R] T} {β : D →ₗ[R] A} (U : SplitPair i β)
  {P : Pairing R X Y RationalCircle} {a : X →ₗ[R] T × T} {b : Y →ₗ[R] D × D}
  (ha : Function.Bijective a) (hb : Function.Bijective b)

abbrev primal := i.comp U.r
abbrev dual := U.d.comp β

abbrev includeT := (LinearEquiv.ofBijective a ha).symm.toLinearMap.comp (i.prodMap i)
abbrev includeD := (LinearEquiv.ofBijective b hb).symm.toLinearMap.comp (U.d.prodMap U.d)

lemma readT (z : A × A) : a (includeT (i := i) ha z) = (i z.1,i z.2) :=
  (LinearEquiv.ofBijective a ha).apply_symm_apply _

lemma readD (z : A × A) : b (U.includeD hb z) = (U.d z.1,U.d z.2) :=
  (LinearEquiv.ofBijective b hb).apply_symm_apply _

/-- Adjointness of the idempotents on cohomology, expressed in any
bijective pair of linear coordinates. -/
def Natural (P : Pairing R X Y RationalCircle)
    (a : X →ₗ[R] T × T) (b : Y →ₗ[R] D × D) : Prop :=
  ∀ x x' y y', a x' = (U.primal (a x).1, U.primal (a x).2) →
    b y' = (U.dual (b y).1, U.dual (b y).2) → P.pair x' y = P.pair x y'

def pairing (P : Pairing R X Y RationalCircle) : A × A →+ A × A →+ RationalCircle :=
  ((P.pair.comp (includeT (i := i) ha).toAddMonoidHom).flip.comp
    (U.includeD hb).toAddMonoidHom)

lemma projection (natural : U.Natural P a b) (x : X) (y : Y) :
    P.pair (includeT (i := i) ha (U.r (a x).1,U.r (a x).2)) y =
      P.pair x (U.includeD hb (β (b y).1,β (b y).2)) :=
  natural x _ y _ (readT ha _) (U.readD hb _)

lemma injective (inj : Function.Injective P.pair.flip) (natural : U.Natural P a b) :
    Function.Injective (U.pairing ha hb P) := by
  intro z w e
  have h : U.includeD hb z = U.includeD hb w := by
    apply inj
    ext x
    have hz (u : A × A) := U.projection ha hb natural x (U.includeD hb u)
    simp only [readD,bd,Prod.mk.eta] at hz
    change P.pair x (U.includeD hb z) = P.pair x (U.includeD hb w)
    rw [← hz z,← hz w]
    exact DFunLike.congr_fun e (U.r (a x).1,U.r (a x).2)
  have h' := congrArg (fun y => (β (b y).1,β (b y).2)) h
  simpa only [readD,bd,Prod.mk.eta] using h'

def ofNatural (inj : Function.Injective P.pair.flip)
    (cup : ∀ x y, (a x).2 = 0 → (b y).2 = 0 → P.pair x y = 0)
    (natural : U.Natural P a b) : LocalDuality P a b i β where
  scalar := U.pairing ha hb P
  injective := inj
  scalar_injective := U.injective ha hb inj natural
  cup := cup
  natural := by
    intro x y s t d hx hy
    have e := U.projection ha hb natural x y
    rw [hx,hy] at e
    simp only [ri,map_zero] at e
    have h : includeT (i := i) ha (s,t) = x := ha.1 ((readT ha _).trans hx.symm)
    change P.pair (includeT (i := i) ha (s,t)) (U.includeD hb (β d,0)) = _
    rw [h,← e,h]

#print axioms ofNatural
end SplitPair
end NewProof.Selmer
