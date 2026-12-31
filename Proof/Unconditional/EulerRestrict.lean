module

public import Unconditional.EulerInertia

@[expose] public section


/-!
# Restricting the absolute group

The ground field can be imperfect. Only an inequality between the
index of the pointwise stabilizer and the field degree is required.
The quotient injects into the set of embeddings into the algebraic
closure. This avoids a separability assumption on the chosen fields.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.ProfCoh Module
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
variable (M : IntermediateField K (AlgebraicClosure K))

def overEquiv : Ω ≃ₐ[M] AlgebraicClosure M :=
  letI : IsAlgClosure M Ω := ⟨inferInstance,inferInstance⟩
  IsAlgClosure.equiv M Ω (AlgebraicClosure M)

def overEmbedding : Ω →ₐ[K] AlgebraicClosure M := ((overEquiv M).restrictScalars K).toAlgHom

def restriction : Gal(AlgebraicClosure M/M) →* Γ := decompHom M (overEmbedding M)

theorem restriction_continuous : Continuous (restriction M) :=
  continuous_decompHom (overEmbedding M)

theorem restriction_fix (g : Gal(AlgebraicClosure M/M)) {x : Ω} (hx : x ∈ M) :
    restriction M g x = x := by
  apply (overEmbedding M).injective
  change overEmbedding M (decompHom M (overEmbedding M) g x) = overEmbedding M x
  rw [decompHom_apply]
  change g (overEquiv M (algebraMap M Ω ⟨x,hx⟩)) = overEquiv M (algebraMap M Ω ⟨x,hx⟩)
  rw [AlgEquiv.commutes,AlgEquiv.commutes]

theorem restriction_range : (restriction M).range = M.fixingSubgroup := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨t,rfl⟩ x hx
    exact restriction_fix M t hx
  · intro h
    let t : Gal(Ω/M) := AlgEquiv.ofRingEquiv (f:=g.toRingEquiv) (fun x => h x.val x.property)
    refine ⟨(overEquiv M).autCongr t,?_⟩
    apply (decompHom_eq_iff _ _ _).mpr
    intro x
    change overEquiv M (g x) = overEquiv M (t ((overEquiv M).symm (overEquiv M x)))
    rw [AlgEquiv.symm_apply_apply]
    rfl

theorem fixing_index [FiniteDimensional K M] :
    0 < M.fixingSubgroup.index ∧ M.fixingSubgroup.index ≤ finrank K M := by
  let R := Γ ⧸ M.fixingSubgroup
  let i (r : R) : M →ₐ[K] Ω := r.out.toAlgHom.comp M.val
  have hi : Function.Injective i := by
    intro a b h
    have he : (QuotientGroup.mk a.out : R) = QuotientGroup.mk b.out := by
      rw [QuotientGroup.eq,IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h' : a.out x = b.out x := DFunLike.congr_fun h (⟨x,hx⟩ : M)
      change a.out.symm (b.out x) = x
      rw [← h',AlgEquiv.symm_apply_apply]
    exact (Quotient.out_eq' a).symm.trans (he.trans (Quotient.out_eq' b))
  haveI : Finite R := Finite.of_injective i hi
  haveI : Nonempty R := ⟨QuotientGroup.mk 1⟩
  exact ⟨Nat.card_pos,(Nat.card_le_card_of_injective i hi).trans
    (card_algHom_le_finrank K M Ω)⟩

theorem relative_index {Q V : Type} [Group Q] [Group V] [Finite V]
    [FiniteDimensional K M] (r : Γ →* Q) (hr : Function.Surjective r)
    (q : Q →* V) (hq : Function.Surjective q)
    (i : Gal(AlgebraicClosure M/M) →* q.ker) (hi : ∀ g, (i g).val = r (restriction M g))
    {c : ℕ} (hd : finrank K M ≤ c * Nat.card V) :
    Finite (q.ker ⧸ i.range) ∧ Nat.card (q.ker ⧸ i.range) ≤ c := by
  have hm : i.range.map q.ker.subtype = M.fixingSubgroup.map r := by
    rw [← restriction_range]
    ext g
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,⟨a,rfl⟩,(hi a).symm⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,⟨a,rfl⟩,hi a⟩
  have hdiv := M.fixingSubgroup.index_map_dvd hr
  rw [← hm,Subgroup.index_map_subtype,Subgroup.index_ker,q.range_eq_top_of_surjective hq,
    Nat.card_congr Subgroup.topEquiv.toEquiv] at hdiv
  obtain ⟨hp,hle⟩ := fixing_index M
  have ht := Nat.pos_of_dvd_of_pos hdiv hp
  have hpos := Nat.pos_of_mul_pos_right ht
  exact ⟨Nat.finite_of_card_ne_zero hpos.ne',
    Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd hp hdiv).trans (hle.trans hd)) Nat.card_pos⟩

#print axioms relative_index
end GlobalProof.FF.EulerGrowth
end
