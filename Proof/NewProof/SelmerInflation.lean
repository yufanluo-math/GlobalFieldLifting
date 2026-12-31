module

public import NewProof.SelmerSystem
public import Mathlib.Topology.Maps.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Inflation when one prime is added to the support

For coefficients pulled back from the old group, a class descends
precisely when its representative vanishes on the kernel. The new
and old coefficient modules need only be linearly isomorphic.
-/

noncomputable section
namespace NewProof.Selmer
open Topology

variable {R G H : Type} [CommRing R] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]

structure Inflation (A : Action R G) (B : Action R H) where
  q : H →* G
  quotientMap : IsQuotientMap (q : H → G)
  coeff : A.M ≃ₗ[R] B.M
  equiv : ∀ h x, coeff (A.act (q h) x) = B.act h (coeff x)

namespace Inflation
variable {A : Action R G} {B : Action R H} (D : Inflation A B)

def change : (A.restrict D.q D.quotientMap.continuous).Hom B :=
  ⟨D.coeff.toLinearMap,D.equiv⟩

def infl : A.H1 →ₗ[R] B.H1 :=
  D.change.h1.comp (A.res D.q D.quotientMap.continuous)

lemma on_rep (f : A.cycles) :
    D.infl (A.cl f) = B.cl (D.change.z (A.resZ D.q D.quotientMap.continuous f)) := rfl

lemma ker_trivial (h : H) (hh : h ∈ D.q.ker) (x : B.M) : B.act h x = x := by
  obtain ⟨x,rfl⟩ := D.coeff.surjective x
  rw [← D.equiv,show D.q h = 1 from hh,map_one]
  rfl

lemma injective : Function.Injective D.infl := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective x
  change D.infl (A.cl f) = 0 at hx
  rw [D.on_rep, B.zero_iff] at hx
  obtain ⟨z,hz⟩ := hx
  obtain ⟨v,rfl⟩ := D.coeff.surjective z
  apply (A.zero_iff f).mpr
  refine ⟨v,?_⟩
  intro g
  obtain ⟨h,rfl⟩ := D.quotientMap.surjective g
  apply D.coeff.injective
  rw [map_sub,D.equiv]
  exact hz h

lemma eval_infl (h : H) (ha : ∀ x, A.act (D.q h) x = x) (hb : ∀ y, B.act h y = y)
    (x : A.H1) : B.eval h hb (D.infl x) = D.coeff (A.eval (D.q h) ha x) := by
  obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective x
  rfl

lemma descends (f : B.cycles) (zero : ∀ k ∈ D.q.ker, f.val k = 0) :
    B.cl f ∈ D.infl.range := by
  choose s hs using D.quotientMap.surjective
  have agree (h : H) : f.val (s (D.q h)) = f.val h := by
    let k := s (D.q h) * h⁻¹
    have hk : k ∈ D.q.ker := by
      unfold k
      rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]
    have eq : k*h = s (D.q h) := inv_mul_cancel_right _ _
    rw [← eq,f.property.2,zero k hk,zero_add,D.ker_trivial k hk]
  let d : G → A.M := fun g => D.coeff.symm (f.val (s g))
  have de (h : H) : D.coeff (d (D.q h)) = f.val h := by
    unfold d
    rw [D.coeff.apply_symm_apply,agree]
  have lc : IsLocallyConstant d := by
    have eq : d ∘ D.q = D.coeff.symm ∘ f.val := funext fun h => by
      change D.coeff.symm (f.val (s (D.q h))) = _
      rw [agree]
      rfl
    have low : IsLocallyConstant (d ∘ D.q) := eq.symm ▸ (f.property.1.comp D.coeff.symm)
    intro U
    exact D.quotientMap.isCoinducing.isOpen_preimage.mp (low U)
  have mul (a b : G) : d (a*b) = d a + A.act a (d b) := by
    obtain ⟨x,rfl⟩ := D.quotientMap.surjective a
    obtain ⟨y,rfl⟩ := D.quotientMap.surjective b
    apply D.coeff.injective
    rw [← map_mul,de,f.property.2,map_add,D.equiv,de,de]
  let F : A.cycles := ⟨d,lc,mul⟩
  refine ⟨A.cl F,?_⟩
  rw [on_rep]
  exact congrArg B.cl (Subtype.ext (funext de))

lemma descends_iff (f : B.cycles) :
    B.cl f ∈ D.infl.range ↔ ∀ k ∈ D.q.ker, f.val k = 0 := by
  refine ⟨?_,D.descends f⟩
  rintro ⟨x,hx⟩ k hk
  have eq := D.eval_infl k (by
    intro a
    rw [show D.q k = 1 from hk,map_one]
    rfl) (D.ker_trivial k hk) x
  rw [hx,B.eval_cl] at eq
  obtain ⟨g,rfl⟩ := A.d.range.mkQ_surjective x
  have one : g.val 1 = 0 := by
    have hg := g.property.2 1 1
    rw [one_mul,map_one] at hg
    exact add_right_cancel (hg.symm.trans (zero_add _).symm)
  change f.val k = D.coeff (g.val (D.q k)) at eq
  rwa [show D.q k = 1 from hk,one,map_zero] at eq

section Local
variable {U : Type} [Group U] [TopologicalSpace U]
  (a : U →* G) (b : U →* H) (ha : Continuous a) (hb : Continuous b)
  (compat : ∀ u, D.q (b u) = a u)

def localMap : (A.restrict a ha).Hom (B.restrict b hb) where
  map := D.coeff.toLinearMap
  equiv u x := by
    change D.coeff (A.act (a u) x) = B.act (b u) (D.coeff x)
    rw [← compat]
    exact D.equiv _ x

lemma local_square (x : A.H1) : B.res b hb (D.infl x) =
    (D.localMap a b ha hb compat).h1 (A.res a ha x) := by
  obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective x
  apply congrArg (B.restrict b hb).cl
  apply Subtype.ext
  funext u
  change D.coeff (f.val (D.q (b u))) = D.coeff (f.val (a u))
  rw [compat]

end Local
#print axioms injective
#print axioms descends_iff
#print axioms local_square
end Inflation
end NewProof.Selmer
