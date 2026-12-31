module

public import NewProof.LocalInertiaBasic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The kernel consists of the centralizer acting on Frobenius.
The trace on the centralizer has rank one even when the residue
characteristic divides n. -/
noncomputable section
namespace NewProof.Local.Inertia
open Matrix NewProof.Local.Frame Module

variable {R ι β : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : β → GL ι R} {X : GL ι R} {π : R}
local notation "M" => Matrix ι ι R

def kernelProjection (A : β → GL ι R) (X : GL ι R) :
    (tangentMap A X).ker →ₗ[R] central A where
  toFun y := ⟨y.val.1, show boundary A y.val.1 = 0 from funext fun i =>
    congrFun (show tangentMap A X y.val = 0 from y.property) (some i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel_bijective (h : Normalizes A X) : Function.Bijective (kernelProjection A X) := by
  constructor
  · intro y z he
    have h₁ : y.val.1 = z.val.1 := congrArg Subtype.val he
    have hy : delta X y.val.1 + y.val.2.val = 0 :=
      congrFun (show tangentMap A X y.val = 0 from y.property) none
    have hz : delta X z.val.1 + z.val.2.val = 0 :=
      congrFun (show tangentMap A X z.val = 0 from z.property) none
    rw [h₁] at hy
    exact Subtype.ext (Prod.ext h₁ (Subtype.ext (add_left_cancel (hy.trans hz.symm))))
  · intro b
    let y : M × traceless A := (b.val,⟨-delta X b.val,
      (traceless A).neg_mem (h.traceless_delta b.property)⟩)
    refine ⟨⟨y,?_⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    cases i with
    | none => exact add_neg_cancel _
    | some i => exact congrFun (show boundary A b.val = 0 from b.property) i

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem finite_allowed (hp : π ≠ 0) (A : β → GL ι R) (X : GL ι R) :
    Module.Finite R (allowed π A X) := by
  have : Module.Finite R (raw A X) := Module.Finite.range _
  exact sat_finite hp (raw A X)

variable [CharZero R] [Nonempty ι]

theorem trace_rank (A : β → GL ι R) : finrank R (traceless A) + 1 = finrank R (central A) := by
  have hf : finrank R (centralTrace A).range ≤ 1 := by
    simpa using (LinearMap.finrank_le_finrank_of_injective
      (f := (centralTrace A).range.subtype) Subtype.val_injective)
  have h₁ : (1 : M) ∈ central A := mem_central.mpr fun i => (act_one _).symm
  have h₂ : centralTrace A ⟨1,h₁⟩ ≠ 0 := by
    change (1 : M).trace ≠ 0
    rw [trace_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have : Nontrivial (centralTrace A).range :=
    ⟨⟨⟨_,⟨1,h₁⟩,rfl⟩,0,fun he => h₂ (congrArg Subtype.val he)⟩⟩
  have h₃ : 0 < finrank R (centralTrace A).range := Module.finrank_pos
  have h₄ : finrank R (centralTrace A).ker = finrank R (traceless A) :=
    (Submodule.equivMapOfInjective _ (central A).subtype_injective (centralTrace A).ker).finrank_eq
  have h₅ := rank_formula (centralTrace A)
  omega

theorem raw_rank (h : Normalizes A X) : finrank R (raw A X) = Fintype.card ι ^ 2 - 1 := by
  have hk := (LinearEquiv.ofBijective (kernelProjection A X) (kernel_bijective h)).finrank_eq
  have hd := rank_formula (tangentMap A X)
  rw [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one,← sq,hk] at hd
  have ht := trace_rank A
  unfold raw
  omega

theorem allowed_rank (hp : π ≠ 0) (h : Normalizes A X) :
    finrank R (allowed π A X) = Fintype.card ι ^ 2 - 1 := by
  have : Module.Finite R (raw A X) := Module.Finite.range _
  have : Module.Finite R (sat π (raw A X)) := finite_allowed hp _ _
  exact (sat_finrank hp).trans (raw_rank h)

#print axioms allowed_rank
end NewProof.Local.Inertia
