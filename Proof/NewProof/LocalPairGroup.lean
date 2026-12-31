module

public import NewProof.LocalIntertwiner
public import NewProof.LocalGraph

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The group of normalized pairs of §4 at a finite residual quotient H.
P is the image of the prime-to-2 inertia subgroup in this quotient. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing
variable {H ι R : Type} [Group H] [Fintype ι] [DecidableEq ι] [CommRing R]
  {P : Subgroup H} [P.Normal]

section PairGroup
variable [IsLocalRing R] {T : P →* GL ι R} {t : (ResidueField R)ˣ →* Rˣ}

def pairs (T : P →* GL ι R) (t : (ResidueField R)ˣ →* Rˣ) : Subgroup (H × GL ι R) where
  carrier := {x | Normalized t x.2 ∧ ∀ p, T (MulAut.conjNormal x.1 p) = x.2 * T p * x.2⁻¹}
  one_mem' := by
    refine ⟨normalized_one t,?_⟩
    intro p
    simp
  mul_mem' := by
    intro x y hx hy
    refine ⟨hx.1.mul hy.1,?_⟩
    intro p
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,MulAut.mul_apply,hx.2,hy.2,
      _root_.mul_inv_rev,mul_assoc]
  inv_mem' := by
    intro x hx
    refine ⟨hx.1.inv,?_⟩
    intro p
    have h := hx.2 (MulAut.conjNormal x.1⁻¹ p)
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at h
    change T (MulAut.conjNormal x.1⁻¹ p) = x.2⁻¹ * T p * (x.2⁻¹)⁻¹
    rw [h]
    group

def pairProj (T : P →* GL ι R) (t : (ResidueField R)ˣ →* Rˣ) : pairs T t →* H :=
  (MonoidHom.fst _ _).comp (pairs T t).subtype

def pairValue (T : P →* GL ι R) (t : (ResidueField R)ˣ →* Rˣ) : pairs T t →* GL ι R :=
  (MonoidHom.snd _ _).comp (pairs T t).subtype

def pairGraph (hT : ∀ p, Normalized t (T p)) : P →* pairs T t :=
  (P.subtype.prod T).codRestrict (pairs T t) (by
    intro p
    refine ⟨hT p,?_⟩
    intro y
    change T (MulAut.conjNormal (p:H) y) = T p * T y * (T p)⁻¹
    rw [show MulAut.conjNormal (p:H) y = p * y * p⁻¹ from Subtype.ext rfl,
      map_mul,map_mul,map_inv])

theorem pairGraph_normal (hT : ∀ p, Normalized t (T p)) : (pairGraph hT).range.Normal := by
  constructor
  rintro _ ⟨p,rfl⟩ x
  refine ⟨MulAut.conjNormal x.val.1 p,Subtype.ext (Prod.ext ?_ ?_)⟩
  · rfl
  · exact x.property.2 p

theorem pairProj_surjective [Fintype P] [HenselianRing R (maximalIdeal R)]
    (i : ι) {c : R} (hc : c * (Fintype.card P:R) = 1)
    (hd : IsUnit (Fintype.card ι:R)) (ht : ∀ x, residue R (t x).val = x.val)
    (hstable : ∀ g : H, ∃ V : GL ι (ResidueField R), ∀ p : P,
      GeneralLinearGroup.map (residue R) (T (MulAut.conjNormal g p)) * V =
      V * GeneralLinearGroup.map (residue R) (T p)) :
    Function.Surjective (pairProj T t) := by
  intro g
  let Q := T.comp (MulAut.conjNormal (H:=P) g).toMonoidHom
  obtain ⟨V,hv⟩ := hstable g
  obtain ⟨U,_,hn,he⟩ := normalized_intertwiner i hc hd ht T Q V hv
  refine ⟨⟨(g,U),hn,?_⟩,rfl⟩
  intro p
  exact (eq_mul_inv_iff_mul_eq.mpr (he p))

def pairScalar (T : P →* GL ι R) (ht : ∀ x, residue R (t x).val = x.val) :
    (ResidueField R)ˣ →* (pairProj T t).ker :=
  let f : (ResidueField R)ˣ →* H × GL ι R :=
    (1 : (ResidueField R)ˣ →* H).prod ((GeneralLinearGroup.scalar ι).comp t)
  let F := f.codRestrict (pairs T t) (by
    intro x
    refine ⟨normalized_scalar ht x,?_⟩
    intro p
    change T (MulAut.conjNormal 1 p) =
      GeneralLinearGroup.scalar ι (t x) * T p * (GeneralLinearGroup.scalar ι (t x))⁻¹
    rw [map_one,MulAut.one_apply,(scalar_central (t x) (T p)).eq,mul_inv_cancel_right])
  F.codRestrict _ (fun _ => rfl)

theorem pairScalar_injective (i : ι) (T : P →* GL ι R) (ht : ∀ x, residue R (t x).val = x.val) :
    Function.Injective (pairScalar T ht) := by
  intro x y h
  have he : GeneralLinearGroup.scalar ι (t x) = GeneralLinearGroup.scalar ι (t y) :=
    congrArg (fun z : (pairProj T t).ker => z.val.val.2) h
  have h' := congrArg (fun z : Rˣ => residue R z.val) (scalar_injective i he)
  exact Units.ext ((ht x).symm.trans (h'.trans (ht y)))

end PairGroup
variable [IsDomain R] [IsDiscreteValuationRing R] [IsHausdorff (maximalIdeal R) R]
  {T : P →* GL ι R} {t : (ResidueField R)ˣ →* Rˣ}

theorem pair_kernel (i : ι) {π : R} (hπ : Irreducible π)
    (hd : IsUnit (Fintype.card ι:R)) (ht : ∀ x, residue R (t x).val = x.val)
    (hs : Schur ((GeneralLinearGroup.map (residue R)).comp T)) :
    Nat.card (pairProj T t).ker = Nat.card (ResidueField R)ˣ ∧
      ∀ x ∈ (pairProj T t).ker, ∀ y, Commute x y := by
  have onto : Function.Surjective (pairScalar T ht) := by
    intro x
    have hx : x.val.val.1 = 1 := x.property
    have hc (g) : Commute x.val.val.2 (T g) := by
      have hh := x.val.property.2 g
      rw [hx,map_one,MulAut.one_apply,eq_mul_inv_iff_mul_eq] at hh
      exact hh.symm
    obtain ⟨z,hz⟩ := normalized_kernel i hπ hd ht T hs x.val.property.1 hc
    exact ⟨z,Subtype.ext (Subtype.ext (Prod.ext hx.symm hz.symm))⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective _ ⟨pairScalar_injective i T ht,onto⟩)).symm,?_⟩
  intro x hx y
  obtain ⟨z,hz⟩ := onto ⟨x,hx⟩
  have he : (pairScalar T ht z).val = x := congrArg Subtype.val hz
  rw [← he]
  apply Subtype.ext
  exact Prod.ext ((one_mul y.val.1).trans (mul_one _).symm)
    (scalar_central (t z) y.val.2).eq

end NewProof.Local
