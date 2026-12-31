module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Descending a bound on the number of equations

Over a local ring a generating family admits a subfamily of any prescribed
generating length, allowing repetition and zero. We prove this by a
one-generator exchange modulo an arbitrary ideal. The resulting descent
lemma applies to any coefficient extension that contracts extended ideals.
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing

variable {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing S]

omit [IsLocalRing S] in
theorem cancel_unit (J : Ideal S) {x u : S} (hu : IsUnit u) (h : u*x ∈ J) : x ∈ J := by
  obtain ⟨v,rfl⟩ := hu
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using J.mul_mem_left v⁻¹.val h

theorem exchange_proper (K : Ideal S) (t : S) (ht : t ∉ K) :
    t ∉ K ⊔ maximalIdeal S * Ideal.span {t} := by
  intro he
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp he
  obtain ⟨v,hv,rfl⟩ := Ideal.mem_mul_span_singleton.mp hy
  have hu : IsUnit (1-v) :=
    isUnit_of_mem_nonunits_one_sub_self _ (by rw [sub_sub_cancel]; exact (mem_maximalIdeal _).mp hv)
  exact ht (cancel_unit K hu (by rw [sub_mul,one_mul,← eq_sub_iff_add_eq.mpr hxy]; exact hx))

theorem exchange_one (K : Ideal S) {t x : S}
    (hx : x ∈ K ⊔ Ideal.span {t}) (hn : x ∉ K ⊔ maximalIdeal S * Ideal.span {t}) :
    K ⊔ Ideal.span {x} = K ⊔ Ideal.span {t} := by
  apply le_antisymm (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  apply sup_le le_sup_left
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hv : IsUnit v := by
    by_contra h
    exact hn (Submodule.mem_sup.mpr
      ⟨a,ha,t*v,Ideal.mem_mul_span_singleton.mpr ⟨v,(mem_maximalIdeal _).mpr h,mul_comm _ _⟩,he⟩)
  apply cancel_unit _ hv
  rw [mul_comm, eq_sub_iff_add_eq'.mpr he]
  exact Submodule.mem_sup.mpr ⟨-a,K.neg_mem ha,x,Ideal.subset_span rfl,by ring⟩

omit [IsLocalRing S] in
theorem span_cons {d : ℕ} (x : S) (T : Fin d → S) :
    Ideal.span (Set.range (Fin.cons (α := fun _ => S) x T)) =
      Ideal.span {x} ⊔ Ideal.span (Set.range T) := by
  have h : Set.range (Fin.cons (α := fun _ => S) x T) = insert x (Set.range T) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  rw [h,Ideal.span_insert]

theorem choose_generators (X : Set S) (hx : 0 ∈ X) (J : Ideal S)
    {c : ℕ} (T : Fin c → S) (ht : J ⊔ Ideal.span X = J ⊔ Ideal.span (Set.range T)) :
    ∃ U : Fin c → S, (∀ i, U i ∈ X) ∧ J ⊔ Ideal.span X = J ⊔ Ideal.span (Set.range U) := by
  classical
  induction c generalizing J with
  | zero => exact ⟨T,fun i => i.elim0,ht⟩
  | succ d ih =>
    let Y := fun i : Fin d => T i.succ
    let K := J ⊔ Ideal.span (Set.range Y)
    have he : J ⊔ Ideal.span X = K ⊔ Ideal.span {T 0} := by
      have hT : T = Fin.cons (α := fun _ => S) (T 0) Y := by
        funext i; cases i using Fin.cases <;> rfl
      rw [ht,congrArg (fun f => Ideal.span (Set.range f)) hT,span_cons]
      unfold K; rw [← sup_assoc,sup_right_comm J (Ideal.span {T 0})]
    have hz : ∃ x ∈ X, K ⊔ Ideal.span {x} = J ⊔ Ideal.span X := by
      by_cases h₀ : T 0 ∈ K
      · refine ⟨0,hx,?_⟩
        rw [he,sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h₀)]
        exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (K.zero_mem))
      · let L := K ⊔ maximalIdeal S * Ideal.span {T 0}
        have hN : ¬ X ⊆ (L : Set S) := by
          intro h
          have hl : J ⊔ Ideal.span X ≤ L :=
            sup_le (le_sup_left.trans le_sup_left) (Ideal.span_le.mpr h)
          rw [he] at hl
          exact exchange_proper K _ h₀ ((Ideal.span_singleton_le_iff_mem _).mp
            (le_sup_right.trans hl))
        obtain ⟨x,hx',hn⟩ := Set.not_subset.mp hN
        have hX : Ideal.span X ≤ K ⊔ Ideal.span {T 0} := le_sup_right.trans he.le
        exact ⟨x,hx',(exchange_one K (hX (Ideal.subset_span hx')) hn).trans he.symm⟩
    obtain ⟨x,hx',he'⟩ := hz
    have h' : J ⊔ Ideal.span {x} ⊔ Ideal.span X = J ⊔ Ideal.span {x} ⊔ Ideal.span (Set.range Y) := by
      rw [sup_assoc,sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.subset_span hx')),sup_right_comm]
      exact he'.symm
    obtain ⟨U,hu,heU⟩ := ih _ Y h'
    refine ⟨Fin.cons (α := fun _ => S) x U,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx'
      | succ j => exact hu j
    · rw [span_cons,← sup_assoc,← heU,sup_assoc,
        sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span hx'))]

theorem descend_generators (f : R →+* S)
    (contract : ∀ I : Ideal R, Ideal.comap f (I.map f) = I)
    (J : Ideal R) {c : ℕ} (T : Fin c → S) (ht : J.map f = Ideal.span (Set.range T)) :
    ∃ F : Fin c → R, J = Ideal.span (Set.range F) := by
  let X := f '' (J : Set R)
  have hm : J.map f = Ideal.span X := by
    unfold X
    rw [← Ideal.map_span,Ideal.span_eq]
  obtain ⟨U,hu,hU⟩ := choose_generators X ⟨0,J.zero_mem,map_zero f⟩ ⊥ T
    (by rw [← hm, ht])
  simp at hU
  choose F _ hF using hu
  have he : U = f ∘ F := funext fun i => (hF i).symm
  refine ⟨F,?_⟩
  calc
    J = Ideal.comap f (J.map f) := (contract _).symm
    _ = Ideal.comap f ((Ideal.span (Set.range F)).map f) := by
      rw [hm,hU,he,Set.range_comp,Ideal.map_span]
    _ = _ := contract _

#print axioms descend_generators
end NewProof.Framed
