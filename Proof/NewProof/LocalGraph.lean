module

public import NewProof.LocalCentral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Quotient by the graph of the inertia lift and return to the original
source group. Uniqueness in the pullback proves both multiplicativity and
local constancy. -/
noncomputable section
namespace NewProof.Local
variable {E H G : Type} [Group E] [Group H] [Group G]
  {π : E →* H} {P : Subgroup H} [P.Normal] {t : P →* E} [t.range.Normal]

omit [P.Normal] [t.range.Normal] in
theorem graph_le (ht : ∀ p, π (t p) = p) : t.range ≤ P.comap π := by
  rintro _ ⟨p,rfl⟩
  change π (t p) ∈ P
  rw [ht]
  exact p.property

abbrev graphMap (ht : ∀ p, π (t p) = p) : E ⧸ t.range →* H ⧸ P :=
  QuotientGroup.map t.range P π (graph_le ht)

omit [P.Normal] in
theorem graph_unique (ht : ∀ p, π (t p) = p) {x y : E} (he : π x = π y)
    (hq : QuotientGroup.mk' t.range x = QuotientGroup.mk' t.range y) : x = y := by
  obtain ⟨p,hp⟩ := QuotientGroup.eq_iff_div_mem.mp hq
  have hz : p = 1 := by
    apply Subtype.ext
    rw [← ht p,hp,map_div,he,div_eq_mul_inv,mul_inv_cancel]
    rfl
  rw [hz,map_one] at hp
  exact div_eq_one.mp hp.symm

theorem graph_pair (ht : ∀ p, π (t p) = p) (x : H) (y : E ⧸ t.range)
    (he : QuotientGroup.mk' P x = graphMap ht y) :
    ∃ z : E, π z = x ∧ QuotientGroup.mk' t.range z = y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  have hx : x / π a ∈ P := QuotientGroup.eq_iff_div_mem.mp he
  let p : P := ⟨_,hx⟩
  have hq : QuotientGroup.mk' t.range (t p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨p,rfl⟩
  refine ⟨t p * a,?_,?_⟩
  · rw [map_mul,ht]
    exact div_mul_cancel _ _
  · rw [map_mul,hq,one_mul]; rfl

theorem graph_kernel (ht : ∀ p, π (t p) = p) (hz : ∀ x ∈ π.ker, ∀ y, Commute x y) :
    Nat.card (graphMap ht).ker ∣ Nat.card π.ker ∧
      ∀ x ∈ (graphMap ht).ker, ∀ y, Commute x y := by
  let q := QuotientGroup.mk' t.range
  let f : π.ker →* (graphMap ht).ker :=
    (q.comp π.ker.subtype).codRestrict _ (by
      intro a
      change QuotientGroup.mk' P (π a) = 1
      rw [MonoidHom.mem_ker.mp a.property,map_one])
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z,hz,hq⟩ := graph_pair ht 1 x
      ((map_one _).trans (MonoidHom.mem_ker.mp x.property).symm)
    exact ⟨⟨z,hz⟩,Subtype.ext hq⟩
  refine ⟨Subgroup.card_dvd_of_surjective f hf,?_⟩
  intro x hx y
  obtain ⟨z,hz'⟩ := hf ⟨x,hx⟩
  have he : q z = x := congrArg Subtype.val hz'
  obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective y
  rw [← he]
  exact (hz _ z.property w).map q

variable [TopologicalSpace G] [IsTopologicalGroup G] [Finite E]
  {J : Subgroup (H ⧸ P)} [J.Normal] {N : Subgroup G} {φ : G} {γ : G →* H}

theorem lift_through_graph (u : Unramified N φ) (hs : Function.Surjective π)
    (hz : ∀ x ∈ π.ker, ∀ y, Commute x y) (ht : ∀ p, π (t p) = p)
    (hc : Nat.Coprime (Nat.card π.ker) (Nat.card J))
    (hl : IsLocallyConstant γ) (hn : ∀ g ∈ N, QuotientGroup.mk' P (γ g) ∈ J) :
    ∃ σ : G →* E, IsLocallyConstant σ ∧ (∀ g, π (σ g) = γ g) ∧
      ∀ g ∈ N, ∀ p : P, γ g = p → σ g = t p := by
  have hbar : Function.Surjective (graphMap ht) := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := hs a
    exact ⟨QuotientGroup.mk' t.range b,rfl⟩
  obtain ⟨hd,hz'⟩ := graph_kernel ht hz
  let γ' := (QuotientGroup.mk' P).comp γ
  have hl' : IsLocallyConstant γ' := hl.comp _
  obtain ⟨B,hB,he,hN⟩ := central_lift u hbar hz' (Nat.Coprime.of_dvd_left hd hc) hl' hn
  choose s hs₁ hs₂ using fun g => graph_pair ht (γ g) (B g) (he g).symm
  have hm (g h) : s (g*h) = s g * s h := by
    apply graph_unique ht
    · rw [hs₁,map_mul,map_mul,hs₁,hs₁]
    · rw [hs₂,map_mul,map_mul,hs₂,hs₂]
  refine ⟨MonoidHom.mk' s hm,?_,hs₁,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq s).mpr
    intro g
    filter_upwards [hl.eventually_eq g,hB.eventually_eq g] with y hy hy'
    apply graph_unique ht
    · rw [hs₁,hs₁,hy]
    · rw [hs₂,hs₂,hy']
  · intro g hg p hp
    change s g = t p
    apply graph_unique ht
    · rw [hs₁,hp,ht]
    · have he : γ' g = 1 := (QuotientGroup.eq_one_iff _).mpr (hp.symm ▸ p.property)
      rw [hs₂,hN g hg he]
      exact ((QuotientGroup.eq_one_iff _).mpr (show t p ∈ t.range from ⟨p,rfl⟩)).symm

end NewProof.Local
