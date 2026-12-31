module

public import NewProof.LocalPairGroup
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Extension of a constituent of the prime-to-p inertia image. This
argument also works at p = 2. The finite quotient H can be taken to be the
residual image of the stabilizer, with P its prime-to-p inertia image. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing
variable {G H R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [Finite H] [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p] [Finite (ResidueField R)]
  {P : Subgroup H} [P.Normal] {N : Subgroup G} {φ : G}
  {J : Subgroup (H ⧸ P)} [J.Normal] {γ : G →* H}

omit [Fact p.Prime] in
theorem residue_unit_coprime (k : Type) [Field k] [Finite k] [CharP k p] :
    (Nat.card kˣ).Coprime p := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨n,hp,h⟩ := FiniteField.card k p
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,Nat.card_units,Nat.card_eq_fintype_card]
  intro hd
  have h' : p ∣ Fintype.card k := h.symm ▸ dvd_pow_self p n.ne_zero
  have h₁ : p ∣ 1 := by
    have he := Nat.dvd_sub h' hd
    rwa [Nat.sub_sub_self Fintype.card_pos] at he
  exact hp.not_dvd_one h₁

omit [Fact p.Prime] in
theorem unit_of_order_prime_to (R : Type) [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) p] {m : ℕ} (hm : ¬ p ∣ m) : IsUnit (m:R) := by
  rw [← residue_ne_zero_iff_isUnit,map_natCast,ne_eq,CharP.cast_eq_zero_iff]
  exact hm

/-- An arbitrary constituent stabilizer with the finite inertia hypotheses
used in §4. The image of N in H/P is contained in a p-group J. The
restriction on the prime-to-p part is an actual equality of matrices. -/
theorem extend_constituent (u : Unramified N φ) (hl : IsLocallyConstant γ)
    (hn : ∀ g ∈ N, QuotientGroup.mk' P (γ g) ∈ J)
    (hj : IsPGroup p J) (hp : ¬ p ∣ Nat.card P)
    (i : ι) (t : (ResidueField R)ˣ →* Rˣ) (ht : ∀ x, residue R (t x).val = x.val)
    (τ : P →* GL ι (ResidueField R)) (hs : Schur τ)
    (stable : ∀ g : H, ∃ V : GL ι (ResidueField R), ∀ y,
      τ (MulAut.conjNormal g y) * V = V * τ y) :
    IsUnit (Fintype.card ι:R) ∧
      ∃ (T : P →* GL ι R) (U : G →* GL ι R),
        (∀ y, GeneralLinearGroup.map (residue R) (T y) = τ y ∧
          GeneralLinearGroup.det (T y) = t (GeneralLinearGroup.det (τ y))) ∧
        IsLocallyConstant U ∧ (∀ g, Normalized t (U g)) ∧
        (∀ g, ∀ y, T (MulAut.conjNormal (γ g) y) = U g * T y * (U g)⁻¹) ∧
        ∀ g ∈ N, ∀ y : P, γ g = y → U g = T y := by
  let : Fintype P := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hp
  have hu := unit_of_order_prime_to R hp
  have hd : IsUnit (Fintype.card ι:R) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    have he := hu.map (residue R)
    rw [map_natCast] at he
    exact (hs.dimension i he).ne_zero
  let c := hu.unit⁻¹.val
  have hc : c * (Fintype.card P:R) = 1 := hu.unit.inv_val
  obtain ⟨T,hT⟩ := prime_to_p_teich hc t ht τ
  have hτ : (GeneralLinearGroup.map (residue R)).comp T = τ :=
    DFunLike.ext _ _ fun y => (hT y).1
  have hnorm : ∀ y, Normalized t (T y) := fun y => normalized_teich ht (hT y).2
  have hsur : Function.Surjective (pairProj T t) := by
    apply pairProj_surjective i hc hd ht
    intro g
    obtain ⟨V,hv⟩ := stable g
    refine ⟨V,fun y => ?_⟩
    rw [(hT _).1,(hT _).1,hv]
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨hcard,hz⟩ := pair_kernel (T:=T) i hπ hd ht (hτ.symm ▸ hs)
  have hcop : Nat.Coprime (Nat.card (pairProj T t).ker) (Nat.card J) := by
    obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp hj
    rw [hcard,hm]
    exact (residue_unit_coprime (p:=p) (ResidueField R)).pow_right m
  let : Finite (pairs T t) := by
    apply Nat.finite_of_card_ne_zero
    rw [← (pairProj T t).ker.card_mul_index,hcard,Subgroup.index_ker]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  let : (pairGraph hnorm).range.Normal := pairGraph_normal hnorm
  obtain ⟨V,hV,hπV,hN⟩ := lift_through_graph (t:=pairGraph hnorm) u hsur hz
    (fun _ => rfl) hcop hl hn
  let U := (pairValue T t).comp V
  refine ⟨hd,T,U,hT,hV.comp (pairValue T t),fun g => (V g).property.1,?_,?_⟩
  · intro g y
    rw [← hπV g]; exact (V g).property.2 y
  · intro g hg y hy
    exact congrArg (pairValue T t) (hN g hg y hy)

end NewProof.Local
