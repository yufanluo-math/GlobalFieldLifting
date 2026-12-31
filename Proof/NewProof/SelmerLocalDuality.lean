module

public import NewProof.SelmerTate

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local duality before choosing coordinates

The local pairing is given on cohomology. Its injectivity on the
dual side, vanishing of unramified cup products, and naturality
along the primal line are the needed local duality statements.
-/
noncomputable section
namespace NewProof.Selmer
variable {R A T D X Y : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

structure LocalDuality (P : Pairing R X Y RationalCircle)
    (a : X →ₗ[R] T × T) (b : Y →ₗ[R] D × D)
    (root : A →ₗ[R] T) (beta : D →ₗ[R] A) where
  scalar : A × A →+ A × A →+ RationalCircle
  injective : Function.Injective P.pair.flip
  scalar_injective : Function.Injective scalar
  cup : ∀ x y, (a x).2 = 0 → (b y).2 = 0 → P.pair x y = 0
  natural : ∀ x y s t d, a x = (root s,root t) → b y = (d,0) →
    scalar (beta d,0) (s,t) = P.pair x y

namespace LocalDuality
variable {P : Pairing R X Y RationalCircle}
    {a : X →ₗ[R] T × T} {b : Y →ₗ[R] D × D}
    {root : A →ₗ[R] T} {beta : D →ₗ[R] A}
    (U : LocalDuality P a b root beta) (ha : Function.Bijective a) (hb : Function.Bijective b)

def compare (P : Pairing R X Y RationalCircle) (ha : Function.Bijective a)
    (hb : Function.Bijective b) : Pairing R (T × T) (D × D) RationalCircle where
  pair := ((P.pair.comp (LinearEquiv.ofBijective a ha).symm.toLinearMap.toAddMonoidHom).flip.comp
    (LinearEquiv.ofBijective b hb).symm.toLinearMap.toAddMonoidHom).flip
  balanced := by
    let e := LinearEquiv.ofBijective a ha
    let f := LinearEquiv.ofBijective b hb
    intro r x y
    change P.pair (e.symm x) (f.symm (r • y)) = P.pair (e.symm (r • x)) (f.symm y)
    rw [map_smul f.symm,map_smul e.symm,P.balanced]

lemma coordinates (P : Pairing R X Y RationalCircle) (x : X) (y : Y) :
    (compare P ha hb).pair (a x) (b y) = P.pair x y := by
  let e := LinearEquiv.ofBijective a ha
  let f := LinearEquiv.ofBijective b hb
  change P.pair (e.symm (e x)) (f.symm (f y)) = _
  rw [e.symm_apply_apply,f.symm_apply_apply]

def inCoordinates : TamePairing root beta where
  tate := compare P ha hb
  scalar := U.scalar
  injective := by
    intro y z h
    obtain ⟨y,rfl⟩ := hb.2 y
    obtain ⟨z,rfl⟩ := hb.2 z
    apply congrArg b
    apply U.injective
    ext x
    have eq : (compare P ha hb).pair (a x) (b y) = (compare P ha hb).pair (a x) (b z) :=
      DFunLike.congr_fun h (a x)
    rw [coordinates,coordinates] at eq
    exact eq
  scalar_injective := U.scalar_injective
  cup := by
    intro d t
    obtain ⟨x,hx⟩ := ha.2 (t,0)
    obtain ⟨y,hy⟩ := hb.2 (d,0)
    rw [← hx,← hy,coordinates]
    exact U.cup x y (congrArg Prod.snd hx) (congrArg Prod.snd hy)
  natural := by
    intro d s t
    obtain ⟨x,hx⟩ := ha.2 (root s,root t)
    obtain ⟨y,hy⟩ := hb.2 (d,0)
    rw [← hx,← hy,coordinates]
    exact U.natural _ _ _ _ _ hx hy

#print axioms inCoordinates
end LocalDuality
end NewProof.Selmer
