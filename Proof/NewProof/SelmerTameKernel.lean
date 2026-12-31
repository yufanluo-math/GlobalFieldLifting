module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerTameEval

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The inertia generator in a ramification quotient

We derive the detection statement on the image of inertia from
the primary tame presentation and the pro-prime-to-p property of
the kernel. The original local group need not inject into the
global group or any ramification quotient.
-/
noncomputable section
namespace NewProof.Selmer
open Topology
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {I : Subgroup H} {p q : ℕ}

structure Presentation (I : Subgroup H) (p q : ℕ) where
  φ : H
  τ : H
  P : Subgroup H
  normal : P.Normal
  prime : Local.ProPrimeTo P p
  tame : Local.PrimaryTame P φ τ p q
  inertia : I = (Subgroup.closure (insert τ (P : Set H))).topologicalClosure

namespace Presentation
variable (B : Presentation I p q)

lemma tau_mem : B.τ ∈ I := by
  apply (congrArg (fun K : Subgroup H => B.τ ∈ K) B.inertia).mpr
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_insert _ _))

lemma le : B.P ≤ I := by
  apply (congrArg (fun K : Subgroup H => B.P ≤ K) B.inertia).mpr
  exact fun x h => Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ h))

variable {E : Type} [Group E] {k : ℕ}

theorem primary_vanish (hp : p.Prime) (f : H → E)
    (lf : IsLocallyConstant f) (fin : (Set.range f).Finite)
    (mul : ∀ x ∈ I, ∀ y ∈ I, f (x*y) = f x * f y)
    (exp : ∀ x ∈ I, f x ^ (p^k) = 1) :
    ∀ x ∈ B.P, f x = 1 := by
  have one : f 1 = 1 := by
    have e := mul 1 I.one_mem 1 I.one_mem
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  let A : B.P →* E :=
    { toFun := fun x => f x
      map_one' := one
      map_mul' := fun x y => mul x (B.le x.property) y (B.le y.property) }
  have fa : Finite A.range := (fin.subset (t := (A.range : Set E)) (by
    rintro z ⟨a,rfl⟩
    exact ⟨a,rfl⟩)).to_subtype
  have lc : IsLocallyConstant A.rangeRestrict := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(lf.comp_continuous (continuous_subtype_val (p := fun a => a ∈ B.P))).eventually_eq x]
      with y h
    exact Subtype.ext h
  have coprime : Nat.Coprime (p^k) (Nat.card A.rangeRestrict.range) :=
    (hp.coprime_iff_not_dvd.mpr (B.prime _ lc)).pow_left k
  intro a ha
  let x : A.rangeRestrict.range := ⟨A.rangeRestrict ⟨a,ha⟩,⟨⟨a,ha⟩,rfl⟩⟩
  have hpow : x^(p^k) = 1 := Subtype.ext (Subtype.ext (exp a (B.le ha)))
  have div := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard x)
  rw [coprime.gcd_eq_one] at div
  have h := orderOf_eq_one_iff.mp (Nat.dvd_one.mp div)
  exact congrArg (fun z : A.rangeRestrict.range => z.val.val) h

include B in
theorem vanishes (hp : p.Prime) (f : H → E)
    (lf : IsLocallyConstant f) (fin : (Set.range f).Finite)
    (mul : ∀ x ∈ I, ∀ y ∈ I, f (x*y) = f x * f y)
    (exp : ∀ x ∈ I, f x ^ (p^k) = 1) (tau : f B.τ = 1) :
    ∀ x ∈ I, f x = 1 := by
  have one : f 1 = 1 := by
    have e := mul 1 I.one_mem 1 I.one_mem
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  let N : Subgroup H :=
    { carrier := {x | x ∈ I ∧ f x = 1}
      one_mem' := ⟨I.one_mem,one⟩
      mul_mem' := by
        rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
        exact ⟨I.mul_mem hx hy,by rw [mul x hx y hy,fx,fy,one_mul]⟩
      inv_mem' := by
        rintro x ⟨hx,fx⟩
        have e := mul x hx x⁻¹ (I.inv_mem hx)
        rw [mul_inv_cancel,one,fx,one_mul] at e
        exact ⟨I.inv_mem hx,e.symm⟩ }
  have h : Subgroup.closure (insert B.τ (B.P : Set H)) ≤ N := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|hx)
    · exact ⟨B.tau_mem,tau⟩
    · exact ⟨B.le hx,B.primary_vanish hp f lf fin mul exp x hx⟩
  intro x hx
  rw [B.inertia] at hx
  exact closure_minimal (s := (Subgroup.closure (insert B.τ (B.P : Set H)) : Set H))
    (fun _ h' => (h h').2) (lf.isClosed_fiber 1) hx

theorem powers (f : H →* E) (lc : IsLocallyConstant f) (un : I ≤ f.ker) (x : H) :
    ∃ m : ℤ, f x = f B.φ ^ m := by
  let N := (Subgroup.zpowers (f B.φ)).comap f
  have sub : Subgroup.closure (insert B.φ (insert B.τ (B.P : Set H))) ≤ N := by
    apply (Subgroup.closure_le _).mpr
    rintro z (rfl|rfl|hz)
    · exact Subgroup.mem_zpowers _
    · change f B.τ ∈ Subgroup.zpowers (f B.φ)
      rw [show f B.τ = 1 from un B.tau_mem]
      exact Subgroup.one_mem _
    · change f z ∈ Subgroup.zpowers (f B.φ)
      rw [show f z = 1 from un (B.le hz)]
      exact Subgroup.one_mem _
  have closed : IsClosed (N : Set H) := by
    rw [← isOpen_compl_iff]
    exact lc ((Subgroup.zpowers (f B.φ) : Set E)ᶜ)
  have dense := Subgroup.topologicalClosure_minimal _ sub closed
  rw [B.tame.dense] at dense
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp
    (show f x ∈ Subgroup.zpowers (f B.φ) from dense (Subgroup.mem_top x))
  exact ⟨m,hm.symm⟩

variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] (loc : H →* G) (hl : Continuous loc) (π : G →* Q)

def inQuotient (hp : p.Prime)
    (ker : π.ker = (Subgroup.normalClosure (I.map loc : Set G)).topologicalClosure) :
    Inflation.Tame π p where
  inertia := I.map loc
  τ := loc B.τ
  mem := ⟨_,B.tau_mem,rfl⟩
  kernel := ker
  generator := by
    intro E _ f lc mul k exp tau
    rintro _ ⟨x,hx,rfl⟩
    exact B.vanishes hp (f ∘ loc) (lc.comp_continuous hl)
      (lc.range_finite.subset (Set.range_comp_subset_range _ _))
      (fun a ha b hb => by
        dsimp only [Function.comp_apply]; rw [map_mul]
        exact mul _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩)
      (fun a ha => exp _ ⟨a,ha,rfl⟩) tau x hx

#print axioms inQuotient
end Presentation
end NewProof.Selmer
