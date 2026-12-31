module

public import NewProof.LocalUnramified
public import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Splitting the central extension on a tame quotient. The finite quotient
of tame inertia has order coprime to the central kernel, and Frobenius is
lifted freely on the unramified quotient. The source need not be finite. -/
noncomputable section
namespace NewProof.Local
variable {E H G : Type} [Group E] [Group H] [Group G]
  {π : E →* H} {J : Subgroup H} {n : ℕ}

theorem coprime_section (hs : Function.Surjective π)
    (hc : Nat.Coprime (Nat.card π.ker) (Nat.card H)) :
    ∃ s : H →* E, ∀ x, π (s x) = x := by
  have hi : π.ker.index = Nat.card H :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hs).toEquiv
  obtain ⟨L,hL⟩ := Subgroup.exists_right_complement'_of_coprime (hi.symm ▸ hc :
    Nat.Coprime (Nat.card π.ker) π.ker.index)
  let f := π.comp L.subtype
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have hd : (a:E) * (b:E)⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]; exact he
      exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hL.disjoint hd
        (L.mul_mem a.property (L.inv_mem b.property))))
    · intro x
      obtain ⟨a,rfl⟩ := hs x
      obtain ⟨b,hb,l,hl,h⟩ := Subgroup.mem_sup_of_normal_left.mp
        (show a ∈ π.ker ⊔ L by rw [hL.sup_eq_top]; exact Subgroup.mem_top _)
      refine ⟨⟨l,hl⟩,?_⟩
      change π l = π a
      rw [← h,map_mul,MonoidHom.mem_ker.mp hb,one_mul]
  let e := MulEquiv.ofBijective f hf
  exact ⟨L.subtype.comp e.symm.toMonoidHom,fun x => e.apply_symm_apply x⟩

theorem inertia_section (hs : Function.Surjective π)
    (hc : Nat.Coprime (Nat.card π.ker) (Nat.card J)) :
    ∃ s : J →* E, ∀ x, π (s x) = x := by
  let L := J.comap π
  let f : L →* J := (π.comp L.subtype).codRestrict J (fun x => x.property)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := hs x
    have he : a ∈ L := by change π a ∈ J; rw [ha]; exact x.property
    exact ⟨⟨a,he⟩,Subtype.ext ha⟩
  let u : f.ker →* π.ker := (L.subtype.comp f.ker.subtype).codRestrict π.ker
    (fun x => congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
  have hu : Function.Injective u :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.val) he))
  obtain ⟨s,he⟩ := coprime_section hf
    (Nat.Coprime.of_dvd_left (Subgroup.card_dvd_of_injective u hu) hc)
  exact ⟨L.subtype.comp s,fun x => congrArg Subtype.val (he x)⟩

theorem central_unique (hz : ∀ x ∈ π.ker, ∀ y, Commute x y)
    (hc : Nat.Coprime (Nat.card π.ker) n) {x y : E}
    (he : π x = π y) (hx : x^n = 1) (hy : y^n = 1) : x = y := by
  have h : x*y⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have ha : (x*y⁻¹)^(Nat.card π.ker) = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x:=(⟨_,h⟩ : π.ker)))
  have hb := (hz _ h y).mul_pow n
  rw [inv_mul_cancel_right,hx,hy,mul_one] at hb
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb.symm)
  rw [hc.gcd_eq_one] at hd
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))

theorem inertia_section_conj (hz : ∀ x ∈ π.ker, ∀ y, Commute x y)
    (hc : Nat.Coprime (Nat.card π.ker) (Nat.card J)) {s : J →* E}
    (he : ∀ x, π (s x) = x) (a b : J) (y : E)
    (hab : (a:H) = π y * (b:H) * (π y)⁻¹) : s a = y * s b * y⁻¹ := by
  apply central_unique hz hc
  · rw [he,map_mul,map_mul,map_inv,he,hab]
  · rw [← map_pow,pow_card_eq_one',map_one]
  · change (MulAut.conj y (s b))^(Nat.card J) = 1
    rw [← map_pow,← map_pow,pow_card_eq_one',map_one,map_one]

variable [TopologicalSpace G] [IsTopologicalGroup G] [Finite E] [J.Normal]
  {N : Subgroup G} {φ : G} {γ : G →* H}

/-- The central lift can be chosen trivial on those inertia elements
already trivial in the given finite quotient. This last condition is
essential when passing back from the quotient by the graph of P. -/
theorem central_lift (u : Unramified N φ) (hs : Function.Surjective π)
    (hz : ∀ x ∈ π.ker, ∀ y, Commute x y)
    (hc : Nat.Coprime (Nat.card π.ker) (Nat.card J))
    (hl : IsLocallyConstant γ) (hn : ∀ g ∈ N, γ g ∈ J) :
    ∃ σ : G →* E, IsLocallyConstant σ ∧ (∀ g, π (σ g) = γ g) ∧
      ∀ g ∈ N, γ g = 1 → σ g = 1 := by
  obtain ⟨s,he⟩ := inertia_section hs hc
  obtain ⟨x,hx⟩ := hs (γ φ)
  obtain ⟨F,hf,hu,hφ⟩ := u.finite x
  let q := QuotientGroup.mk' J
  have hq : q.comp γ = q.comp (π.comp F) := by
    apply u.unique _ _ (hl.comp q) ((hf.comp π).comp q)
    · intro g hg
      exact (QuotientGroup.eq_one_iff (γ g)).mpr (hn g hg)
    · intro g hg
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.comp_apply,
        MonoidHom.mem_ker.mp (hu hg),map_one,map_one]
    · simp only [MonoidHom.comp_apply,hφ,hx]
  have hJ (g) : γ g * (π (F g))⁻¹ ∈ J := by
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp (DFunLike.congr_fun hq g)
  let a : G → J := fun g => ⟨_,hJ g⟩
  have ha (g) : (a g:H) = γ g * (π (F g))⁻¹ := rfl
  have hm (g h : G) : s (a (g*h)) * F (g*h) = s (a g)*F g*(s (a h)*F h) := by
    have hconj : s ((a g)⁻¹ * a (g*h)) = F g * s (a h) * (F g)⁻¹ := by
      apply inertia_section_conj hz hc he
      rw [Subgroup.coe_mul,Subgroup.coe_inv,ha,ha,ha,map_mul,map_mul,map_mul]
      group
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul] at hconj
    rw [hconj,map_mul]
    group
  let σ := MonoidHom.mk' (fun g => s (a g)*F g) hm
  refine ⟨σ,?_,?_,?_⟩
  · have hla : IsLocallyConstant a := by
      apply (IsLocallyConstant.iff_eventually_eq a).mpr
      intro g
      filter_upwards [hl.eventually_eq g,hf.eventually_eq g] with y hy hf'
      exact Subtype.ext (by rw [ha,ha,hy,hf'])
    exact (hla.comp s).mul hf
  · intro g
    change π (s (a g) * F g) = γ g
    rw [map_mul,he,ha,inv_mul_cancel_right]
  · intro g hg he'
    have hg' : F g = 1 := hu hg
    have h : a g = 1 := Subtype.ext (by rw [ha,he',hg',map_one,inv_one,mul_one]; rfl)
    change s (a g) * F g = 1
    rw [h,map_one,hg',mul_one]

end NewProof.Local
