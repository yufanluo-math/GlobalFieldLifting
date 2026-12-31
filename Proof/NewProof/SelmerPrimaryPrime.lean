module

public import NewProof.SelmerPrimaryCyclic
public import NewProof.Chebotarev

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The kernel of p-primary tame inertia is pro-prime-to-p

A finite quotient of the kernel is tested on an open normal subgroup
of the ambient group. Modulo wild inertia, the order of each point
is prime to p. The remaining factor is a power of q.
-/
noncomputable section
namespace NewProof.Selmer.Primary
open Local
set_option maxHeartbeats 180000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Subgroup G} {φ τ : G} {q p : ℕ} (D : Local.Presentation I φ τ q)
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type} [Group E] [Fact p.Prime]

lemma open_subgroup {P : Subgroup G} (A : P →* E) (ha : IsLocallyConstant A) :
    ∃ U : OpenNormalSubgroup G, ∀ x : P, x.val ∈ U → A x = 1 := by
  obtain ⟨s,hs,he⟩ := isOpen_induced_iff.mp (ha.isOpen_fiber 1)
  have same (x : P) : x.val ∈ s ↔ A x = 1 := by
    change x ∈ Subtype.val ⁻¹' s ↔ _
    rw [he]
    rfl
  have one : (1 : G) ∈ s := (same 1).mpr (map_one A)
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs one
  exact ⟨U,fun x hx => (same x).mp (hU hx)⟩

omit [TotallyDisconnectedSpace G] in
lemma power_wild (hW : D.W.Normal) (p : ℕ) [Fact p.Prime] (U : OpenNormalSubgroup G)
    (x : kernel D p) : ∃ m : ℕ, ¬ p ∣ m ∧ ∃ y ∈ (U : Subgroup G), ∃ z ∈ D.W,
      y*z = x.val ^ m := by
  let H := (U : Subgroup G)
  let : H.Normal := U.isNormal'
  let N := H ⊔ D.W
  let : N.Normal := by unfold N; infer_instance
  have ho : IsOpen (N : Set G) := Subgroup.isOpen_mono
    (show H ≤ N from le_sup_left) U.toOpenSubgroup.isOpen
  let : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N ho
  let : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology ho
  let π := QuotientGroup.mk' N
  have hl : IsLocallyConstant (π : G → G ⧸ N) :=
    (IsLocallyConstant.of_discrete (id : G ⧸ N → G ⧸ N)).comp_continuous
      (QuotientGroup.continuous_mk (N := N))
  have hw : D.W ≤ π.ker := fun x hx =>
    (QuotientGroup.eq_one_iff (N := N) x).mpr ((show D.W ≤ N from le_sup_right) hx)
  obtain ⟨n,m,hm,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G ⧸ N)).ne' p (Fact.out : p.Prime).ne_one
  have he := coprime_exponent D π hl hw e x.property
  rw [← map_pow] at he
  exact ⟨m,hm,Subgroup.mem_sup_of_normal_right.mp ((QuotientGroup.eq_one_iff _).mp he)⟩

lemma prime_to (hW : D.W.Normal) (hq : p.Coprime q) (A : kernel D p →* E)
    (ha : IsLocallyConstant A) (x : kernel D p) : ∃ m : ℕ, ¬ p ∣ m ∧ A x ^ m = 1 := by
  obtain ⟨U,hU⟩ := open_subgroup A ha
  obtain ⟨m,hm,y,hy,z,hz,he⟩ := power_wild D hW p U x
  let w := Subgroup.inclusion (wild D p)
  have lc : IsLocallyConstant (A.comp w) :=
    ha.comp_continuous (continuous_subtype_val.subtype_mk _)
  obtain ⟨r,hr⟩ := D.primary (A.comp w) lc ⟨z,hz⟩
  have mem : (x ^ m / w ⟨z,hz⟩).val ∈ U := by
    change x.val ^ m / z ∈ U
    rw [← he,mul_div_cancel_right]
    exact hy
  have eq := hU _ mem
  rw [map_div,div_eq_one,map_pow] at eq
  refine ⟨m * q^r,(Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).mul_right (hq.pow_right r)),?_⟩
  rw [pow_mul,eq]
  exact hr

theorem pro_prime_to (hW : D.W.Normal) (hq : p.Coprime q) :
    ProPrimeTo (kernel D p) p := by
  intro E _ _ A ha hdvd
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨x,rfl⟩ := A.rangeRestrict_surjective z
  obtain ⟨m,hm,e⟩ := prime_to D hW hq A ha x
  exact hm (hz ▸ orderOf_dvd_of_pow_eq_one (show A.rangeRestrict x ^ m = 1 from Subtype.ext e))

#print axioms pro_prime_to
end NewProof.Selmer.Primary
