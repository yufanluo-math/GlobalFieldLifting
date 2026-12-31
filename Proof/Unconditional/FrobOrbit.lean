module

public import Unconditional.FrobZeros
public import Unconditional.FrobPeriod

@[expose] public section


/-!
# Counting points above the rational parameter

Outside a fixed finite set of parameter values, any family of distinct
automorphisms fixing the parameter and the constants acts freely on points.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField IsLocalRing
open scoped Classical

variable {C E I : Type} [Field C] [Field E] [Algebra C E]

def Fixes (C : Type) [Field C] [Algebra C E] (g : E ≃+* E) : Prop :=
  ∀ c : C, g (algebraMap C E c) = algebraMap C E c

theorem pull (x : Geom C E) (g : E ≃+* E) (h : Fixes C g) :
    ∃ z : Geom C E, (∀ b, b ∈ z.1.ring ↔ g b ∈ x.1.ring) ∧
      ∀ b, atPoint z b = atPoint x (g b) := by
  let R := x.1.ring.comap g.toRingHom
  have nt : R ≠ ⊤ := by
    intro hr
    apply x.1.ne_top
    apply top_unique
    intro b _
    obtain ⟨a,rfl⟩ := g.surjective b
    exact (show a ∈ R from hr.symm ▸ ValuationSubring.mem_top _)
  suffices ∀ v : Place C E, v.ring = R →
      ∃ z : Geom C E, (∀ b, b ∈ z.1.ring ↔ g b ∈ x.1.ring) ∧
        ∀ b, atPoint z b = atPoint x (g b) from
    this ⟨R,nt,fun c =>
      show g (algebraMap C E c) ∈ x.1.ring from (h c).symm ▸ x.1.algebraMap_mem c⟩ rfl
  intro v hv
  have ht (b : E) : b ∈ v.ring ↔ g b ∈ x.1.ring := by rw [hv]; rfl
  let j : v.ring →+* x.1.ring :=
    (g.toRingHom.comp v.ring.subtype).codRestrict x.1.ring fun b => (ht _).mp b.property
  haveI : IsLocalHom j := by
    constructor
    intro a ha
    apply notMem_maximalIdeal.mp
    intro hm
    apply notMem_maximalIdeal.mpr ha
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    have ha := ValuationSubring.coe_mem_nonunits_iff.mpr hm
    have ha := (congrArg (fun W : ValuationSubring E => a.val ∈ W.nonunits) hv).mp ha
    exact (Prolong.small_comap (w:=x.1.ring) g.toRingHom a.val).mp ha
  let φ : v.ResidueField →ₐ[C] x.1.ResidueField := {
    toRingHom := ResidueField.map j
    commutes' := by
      intro c
      change ResidueField.map j (residue v.ring (algebraMap C v.ring c)) =
        residue x.1.ring (algebraMap C x.1.ring c)
      rw [ResidueField.map_residue]
      exact congrArg _ (Subtype.ext (h c)) }
  let z : Geom C E := ⟨v,x.2.comp φ⟩
  refine ⟨z,ht,?_⟩
  intro b
  by_cases hb : b ∈ v.ring
  · rw [atPoint_apply z hb, atPoint_apply x ((ht _).mp hb)]
    change x.2 (ResidueField.map j (residue v.ring ⟨b,hb⟩)) = _
    rw [ResidueField.map_residue]
    rfl
  · unfold atPoint
    rw [dif_neg (show b ∉ z.1.ring from hb), dif_neg (mt (ht _).mpr hb)]

variable [IsFunctionField C E]

theorem collide (g f : E ≃+* E) (h : g ≠ f) :
    {x : Geom C E | ∀ b : E, atPoint x (g b) = atPoint x (f b)}.Finite := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (show (g : E → E) ≠ f from
    fun e => h (DFunLike.coe_injective e))
  refine (((poles (g b)).union (poles (f b))).union (poles (g b - f b)⁻¹)).subset ?_
  intro x hx
  by_cases hg : g b ∈ x.1.ring
  · by_cases hf : f b ∈ x.1.ring
    · right
      have he := hx b
      rw [atPoint_apply x hg, atPoint_apply x hf, eval_equal] at he
      exact (x.1.ring.mem_nonunits_iff_or.mp he).resolve_left (sub_ne_zero.mpr hb)
    · exact .inl (.inr hf)
  · exact .inl (.inl hg)

theorem orbit [Finite I] (g : I → E ≃+* E) (hg : Function.Injective g)
    (hc : ∀ i, Fixes C (g i)) {t : E} (ht : Transcendental C t) (htg : ∀ i, g i t = t) :
    ∃ B : ℕ, ∀ s : Finset (AlgebraicClosure C), ∀ T : Finset (Geom C E),
      (∀ x : Geom C E, t ∈ x.1.ring → atPoint x t ∈ s → x ∈ T) →
      s.card * Nat.card I ≤ T.card + B * Nat.card I := by
  let bad (i j : I) : Set (Geom C E) :=
    {x | i ≠ j ∧ ∀ b : E, atPoint x (g i b) = atPoint x (g j b)}
  have fin (i j : I) : (bad i j).Finite := by
    by_cases he : i = j
    · exact Set.finite_empty.subset fun _ hx => (hx.1 he).elim
    exact (collide _ _ (hg.ne he)).subset fun _ hx => hx.2
  let exceptional := ((Set.finite_iUnion fun i => Set.finite_iUnion (fin i)).image
    (fun x => atPoint x t)).toFinset
  refine ⟨exceptional.card,?_⟩
  intro s T hT
  let A := s \ exceptional
  choose x hx ex using fun a : A => point_over ht a.val
  choose z hz ez using fun a : A => fun i => pull (x a) (g i) (hc i)
  have val (a : A) (i : I) : atPoint (z a i) t = a.val := by
    rw [ez,htg,ex]
  let F : (A × I) → T := fun p => ⟨z p.1 p.2, hT _ ((hz _ _ _).mpr (by rw [htg]; exact hx _))
    ((val p.1 p.2).symm ▸ (Finset.mem_sdiff.mp p.1.property).1)⟩
  have hF : Function.Injective F := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have e : z a i = z b j := congrArg Subtype.val h
    have e' : a = b := Subtype.ext ((val a i).symm.trans (by rw [e,val]))
    subst b
    suffices i = j by rw [this]
    by_contra hij
    apply (Finset.mem_sdiff.mp a.property).2
    refine (Set.Finite.mem_toFinset _).mpr ⟨x a,?_,ex a⟩
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hij,?_⟩⟩
    intro u
    rw [← ez a i, ← ez a j, e]
  have h := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  have hsub : s ⊆ A ∪ exceptional := by
    intro a ha
    by_cases e : a ∈ exceptional <;> simp [A,ha,e]
  have hmul := Nat.mul_le_mul_right (Nat.card I)
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  rw [add_mul] at hmul
  exact hmul.trans (Nat.add_le_add_right h _)

#print axioms orbit
end GlobalProof.FF.Count
end
