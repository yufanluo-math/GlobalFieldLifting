module

public import NewProof.LocalWildPrimary
public import NewProof.LocalClosedGenerator
public import MainNumberFourTameRealize433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite presentations of the actual tame quotient. The relation
alone forces inertia to have order prime to the residue characteristic. -/
noncomputable section
namespace NewProof.Local
open GroundTheory.LocalField GroundTheory.ProfCoh ValuativeRel LiftingAudit

theorem inertia_order_unit {k E : Type} [Field k] [Finite k] [Group E] [Finite E]
    {F T : E} (h : F*T*F⁻¹ = T^(Nat.card k)) : (orderOf T : k) ≠ 0 := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨r,hp,hr⟩ := FiniteField.card k (ringChar k)
  have hd : ringChar k ∣ Nat.card k := by
    rw [Nat.card_eq_fintype_card,hr]
    exact dvd_pow_self _ r.property.ne'
  intro he
  have he' := (CharP.cast_eq_zero_iff k (ringChar k) (orderOf T)).mp he
  have hg := Nat.dvd_gcd he' hd
  have pos := Nat.gcd_pos_of_pos_left (Nat.card k) (orderOf_pos T)
  have hlt := Nat.div_lt_self (orderOf_pos T) (hp.one_lt.trans_le (Nat.le_of_dvd pos hg))
  have eq := (MulAut.conj F).orderOf_eq T
  rw [MulAut.conj_apply,h,orderOf_pow] at eq
  exact hlt.ne eq

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω
local notation "I" => inertiaGroup F Ω

theorem standard_presentation (φ τ : G)
    (hφ : unramifiedDegree F Ω φ = Multiplicative.ofAdd 1)
    (hτ : τ ∈ I) (gen : MarkedToralOriginalTameGenerator433 τ) :
    ∃ D : Presentation I φ τ (Nat.card 𝓀[F]), D.W.Normal := by
  have hw : W ≤ I := markedToral_originalWildLeInertia433
  have hd := inertia_dense hw
    (InfiniteGalois.fixingSubgroup_isClosed (maximalUnramifiedExtension F Ω))
    (InfiniteGalois.fixingSubgroup_isClosed (tameExtension F Ω)) hτ gen
  refine ⟨⟨W,hw,wild_primary,hd,?_,?_⟩,inferInstance⟩
  · apply (QuotientGroup.eq_one_iff _).mp
    let f := QuotientGroup.mk' W
    change f (φ*τ*φ⁻¹/τ^(Nat.card 𝓀[F])) = 1
    rw [map_div,map_mul,map_mul,map_inv,map_pow,div_eq_one]
    exact markedToral_originalFrobeniusRelation433 φ hφ ⟨τ,hτ⟩
  · intro E _ _ X Y h
    obtain ⟨A,ha,hw,hx,hy⟩ :=
      LiftingAudit.NumberField.SelmerOriginalPrime.mainNumberFourTameRealize433
        φ τ hφ hτ gen X Y ⟨orderOf Y,orderOf_pos Y⟩ (inertia_order_unit h)
        (pow_orderOf_eq_one Y) h
    exact ⟨A,ha,fun _ hg => hw _ hg,hx,hy⟩

#print axioms standard_presentation
end NewProof.Local
