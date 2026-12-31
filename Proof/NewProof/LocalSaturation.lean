module

public import NewProof.LocalRealize
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Saturation inside a possibly infinite product. Finitely many
evaluations detect every vector in the original finite module, hence
also every vector in the saturation. There is a common denominator
without any assumption on the cardinality of the inertia group. -/
noncomputable section
namespace NewProof.Local.Inertia

variable {R V W β : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {π : R} {L : Submodule R V}

def sat (π : R) (L : Submodule R V) : Submodule R V where
  carrier := {z | ∃ e : ℕ, π^e • z ∈ L}
  zero_mem' := ⟨0,by rw [smul_zero]; exact L.zero_mem⟩
  add_mem' := by
    rintro x y ⟨e,he⟩ ⟨f,hf⟩
    refine ⟨e+f,?_⟩
    rw [smul_add,pow_add,mul_smul,smul_comm (π^e) (π^f),mul_smul]
    exact L.add_mem (L.smul_mem _ he) (L.smul_mem _ hf)
  smul_mem' := by
    rintro a x ⟨e,he⟩
    exact ⟨e,by rw [smul_comm]; exact L.smul_mem _ he⟩

theorem le_sat : L ≤ sat π L := fun x hx => ⟨0,by rwa [pow_zero,one_smul]⟩

theorem sat_of_smul {z : V} (h : π • z ∈ sat π L) : z ∈ sat π L := by
  obtain ⟨e,he⟩ := h
  exact ⟨e+1,by rwa [pow_succ,mul_smul]⟩

def Clears (π : R) (L : Submodule R V) (t : ℕ) : Prop := ∀ z ∈ sat π L, π^t • z ∈ L

theorem exists_clears (π : R) (L : Submodule R V) [Module.Finite R (sat π L)] :
    ∃ t : ℕ, Clears π L t := by
  classical
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := R) (M := sat π L)
  have hpower : ∀ i, ∃ t : ℕ, π^t • (g i).val ∈ L := fun i => (g i).property
  choose t ht using hpower
  let e := Finset.univ.sup t
  refine ⟨e,?_⟩
  intro z hz
  have hm : (⟨z,hz⟩ : sat π L) ∈ Submodule.span R (Set.range g) := by rw [hg]; exact trivial
  apply Submodule.span_induction (p := fun y _ => π^e • y.val ∈ L) _ _ _ _ hm
  · rintro _ ⟨i,rfl⟩
    have hi : t i ≤ e := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel hi,pow_add,mul_smul]
    exact L.smul_mem _ (ht i)
  · rw [Submodule.coe_zero,smul_zero]
    exact L.zero_mem
  · intro x y _ _ hx hy
    rw [Submodule.coe_add,smul_add]
    exact L.add_mem hx hy
  · intro a x _ hx
    rw [Submodule.coe_smul_of_tower,smul_comm]
    exact L.smul_mem a hx

variable [IsDomain R]

theorem rank_formula [Module.Finite R V] (f : V →ₗ[R] W) :
    Module.finrank R f.range + Module.finrank R f.ker = Module.finrank R V := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact f.ker.finrank_quotient_add_finrank

theorem sat_finrank [Module.IsTorsionFree R V] [Module.Finite R L] [Module.Finite R (sat π L)]
    (hp : π ≠ 0) : Module.finrank R (sat π L) = Module.finrank R L := by
  obtain ⟨t,ht⟩ := exists_clears π L
  let f : sat π L →ₗ[R] L := {
    toFun := fun z => ⟨π^t • z.val,ht z z.property⟩
    map_add' := fun x y => Subtype.ext (smul_add _ x.val y.val)
    map_smul' := fun a x => Subtype.ext (smul_comm _ a x.val) }
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := f) (fun _ _ he =>
    Subtype.ext (smul_right_injective V (pow_ne_zero _ hp) (congrArg Subtype.val he))))
    (Submodule.finrank_mono le_sat)

variable [IsDiscreteValuationRing R]

theorem finite_free (R V : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.IsTorsionFree R V] :
    Module.Free R V := by
  obtain ⟨_,_,hs⟩ := Module.Finite.exists_fin (R := R) (M := V)
  exact Module.free_of_finite_type_torsion_free hs

theorem finite_tests [Module.IsTorsionFree R V] (d : ℕ)
    {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hd : Module.finrank R M = d) (f : M →ₗ[R] (β → V)) (hf : Function.Injective f) :
    ∃ s : Finset β, ∀ z, (∀ i ∈ s, f z i = 0) → z = 0 := by
  classical
  induction d using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_cases ht : ∀ z i, f z i = 0
    · exact ⟨∅,fun z _ => hf ((funext (ht z)).trans (map_zero f).symm)⟩
    push Not at ht
    obtain ⟨z,i,hi⟩ := ht
    let E : M →ₗ[R] V := (LinearMap.proj i).comp f
    have : Nontrivial E.range :=
      ⟨⟨⟨E z,z,rfl⟩,0,fun he => hi (congrArg Subtype.val he)⟩⟩
    have hdim := rank_formula E
    have hlt : 0 < Module.finrank R E.range := Module.finrank_pos
    have hk : Module.finrank R E.ker < d := by omega
    obtain ⟨s,hs⟩ := ih _ hk rfl (f.comp E.ker.subtype) (hf.comp Subtype.val_injective)
    refine ⟨insert i s,?_⟩
    intro y hy
    have hy' : y ∈ E.ker := hy i (Finset.mem_insert_self _ _)
    exact congrArg Subtype.val (hs ⟨y,hy'⟩ (fun j hj => hy j (Finset.mem_insert_of_mem hj)))

theorem sat_finite [Module.IsTorsionFree R V] [Module.Finite R V]
    (hp : π ≠ 0) (Z : Submodule R (β → V)) [Module.Finite R Z] :
    Module.Finite R (sat π Z) := by
  obtain ⟨s,hs⟩ := finite_tests _ rfl Z.subtype Subtype.val_injective
  let f : sat π Z →ₗ[R] (s → V) := (LinearMap.funLeft R V Subtype.val).comp (sat π Z).subtype
  apply Module.Finite.of_injective f
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨e,he⟩ := z.property
  have hzero := hs ⟨π^e • z.val,he⟩ (fun i hi => by
    change π^e • z.val i = 0
    have hi' : z.val i = 0 := congrFun hz ⟨i,hi⟩
    rw [hi',smul_zero])
  apply Subtype.ext
  exact smul_right_injective (β → V) (pow_ne_zero e hp)
    ((congrArg Subtype.val hzero).trans (smul_zero _).symm)

end NewProof.Local.Inertia
