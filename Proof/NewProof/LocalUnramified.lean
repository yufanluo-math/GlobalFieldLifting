module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.MixedTame
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Continuous unramified powers from finite cyclic degree maps. No choice
of compatible powers in the coefficient group is needed. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded Selmer
variable {G E R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] [CommRing R] [Fintype ι] [DecidableEq ι] {H : Subgroup G} {φ : G}

/-- The elementary consequences of G/I = Ẑ with arithmetic Frobenius.
In particular, no lifting property for p-adic matrices is part of this input. -/
structure Unramified (H : Subgroup G) (φ : G) : Prop where
  dense : (Subgroup.closure (insert φ (H : Set G))).topologicalClosure = ⊤
  degree : ∀ m : ℕ, 0 < m → ∃ ν : G →* Multiplicative (ZMod m),
    IsLocallyConstant ν ∧ H ≤ ν.ker ∧ ν φ = Multiplicative.ofAdd 1

theorem Unramified.unique (u : Unramified H φ) (A B : G →* E)
    (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (hu : H ≤ A.ker) (hv : H ≤ B.ker) (he : A φ = B φ) : A = B := by
  let L : Subgroup G :=
    { carrier := {g | A g = B g}
      one_mem' := (map_one A).trans (map_one B).symm
      mul_mem' := by
        intro g h hg hh
        exact (map_mul A g h).trans ((congrArg₂ (· * ·) hg hh).trans (map_mul B g h).symm)
      inv_mem' := by
        intro g hg
        exact (map_inv A g).trans ((congrArg Inv.inv hg).trans (map_inv B g).symm) }
  have hle : Subgroup.closure (insert φ (H : Set G)) ≤ L := by
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|hg)
    · exact he
    · exact (MonoidHom.mem_ker.mp (hu hg)).trans (MonoidHom.mem_ker.mp (hv hg)).symm
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  have hclosed : IsClosed (L : Set G) := isClosed_eq ha.continuous hb.continuous
  have hall := Subgroup.topologicalClosure_minimal _ hle hclosed
  rw [u.dense] at hall
  exact DFunLike.ext A B fun g => hall (Subgroup.mem_top g)

/-- Evaluation of a cyclic coordinate. -/
def cyclic (x : E) (m : ℕ) (h : x^m = 1) : Multiplicative (ZMod m) →* E :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift m
    ⟨zmultiplesHom (Additive E) (Additive.ofMul x),by
      change Additive.ofMul (x ^ (m:ℤ)) = Additive.ofMul (1:E)
      rw [zpow_natCast,h]⟩)

theorem cyclic_generator (x : E) (m : ℕ) (h : x^m = 1) :
    cyclic x m h (Multiplicative.ofAdd 1) = x := by
  unfold cyclic
  simp only [AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply]
  have he : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod m)) =
      ((1 : ℤ) : ZMod m) := by simp
  rw [he,ZMod.lift_coe]
  change x ^ (1:ℤ) = x
  rw [zpow_one]

theorem Unramified.finite (u : Unramified H φ) [Finite E] (x : E) :
    ∃ A : G →* E, IsLocallyConstant A ∧ H ≤ A.ker ∧ A φ = x := by
  obtain ⟨ν,hν,hH,hφ⟩ := u.degree _ (orderOf_pos x)
  let f := cyclic x _ (pow_orderOf_eq_one x)
  refine ⟨f.comp ν,hν.comp f,?_,?_⟩
  · intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hH hg),map_one]
  · rw [MonoidHom.comp_apply,hφ]; exact cyclic_generator _ _ _

theorem Unramified.central (u : Unramified H φ) (A : G →* E)
    (ha : IsLocallyConstant A) (hu : H ≤ A.ker) {y : E} (hc : Commute (A φ) y) (g : G) :
    Commute (A g) y := by
  let f := (MulAut.conj y).toMonoidHom
  have he : f.comp A = A := by
    apply u.unique _ _ (ha.comp f) ha _ hu
    · change y * A φ * y⁻¹ = A φ
      rw [hc.symm.eq,mul_inv_cancel_right]
    · intro x hx
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hu hx),map_one]
  have h : y * A g * y⁻¹ = A g := DFunLike.congr_fun he g
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

variable {I : Ideal R} [IsAdicComplete I R] [∀ m, Finite (trunc I m)]
  [TopologicalSpace R]

/-- An integral Frobenius gives a genuine continuous unramified representation
with the prescribed determinant character and centralizing the same T. -/
theorem Unramified.integral (u : Unramified H φ) (hi : IsAdic I)
    {δ : G →* Rˣ} (hl : IsLocallyConstant δ) (hu : H ≤ δ.ker)
    {F T : GL ι R} (hd : GeneralLinearGroup.det F = δ φ) (hc : Commute F T) :
    ∃ P : G →* GL ι R, Continuous P ∧ H ≤ P.ker ∧ P φ = F ∧
      (∀ g, GeneralLinearGroup.det (P g) = δ g ∧ Commute (P g) T) ∧
      ∀ m, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I m) (P g)) := by
  let redM := fun m => GeneralLinearGroup.map (n:=ι) (proj I m)
  choose ρ hρ using fun m => u.finite (redM m F)
  have hcomp {m n} (h : m ≤ n) (g) :
      GeneralLinearGroup.map (Ideal.Quotient.factorPow I h) (ρ n g) = ρ m g := by
    let f := GeneralLinearGroup.map (n:=ι) (Ideal.Quotient.factorPow I h)
    have he : f.comp (ρ n) = ρ m := by
      apply u.unique _ _ ((hρ n).1.comp f) (hρ m).1 _ (hρ m).2.1
      · rw [MonoidHom.comp_apply,(hρ n).2.2,(hρ m).2.2]; rfl
      · intro x hx
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ n).2.1 hx),map_one]
    exact DFunLike.congr_fun he g
  let P := adicRepresentation I ρ hcomp
  have hs (m g) : redM m (P g) = ρ m g := adicRepresentation_reduce I ρ hcomp g m
  refine ⟨P,adicRepresentation_continuous I ρ hcomp hi (fun m => (hρ m).1),?_,
    Mixed.unit_ext I (fun m => (hs m φ).trans (hρ m).2.2),?_,?_⟩
  · intro g hg
    apply Mixed.unit_ext I
    intro m
    exact (hs m g).trans ((MonoidHom.mem_ker.mp ((hρ m).2.1 hg)).trans (map_one _).symm)
  · intro g
    constructor
    · apply adicRepresentation_det I ρ hcomp δ
      intro m
      let v := Units.map (proj I m).toMonoidHom
      have he : GeneralLinearGroup.det.comp (ρ m) = v.comp δ := by
        apply u.unique _ _ ((hρ m).1.comp GeneralLinearGroup.det) (hl.comp v)
        · intro x hx
          rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ m).2.1 hx),map_one]
        · intro x hx
          rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hu hx),map_one]
        · rw [MonoidHom.comp_apply,(hρ m).2.2,GeneralLinearGroup.map_det,hd]; rfl
      exact DFunLike.congr_fun he g
    · show P g * T = T * P g
      apply Mixed.unit_ext I
      intro m
      rw [map_mul,map_mul,hs]
      apply (u.central (ρ m) (hρ m).1 (hρ m).2.1 _ g).eq
      rw [(hρ m).2.2]
      exact hc.map (redM m)
  · intro m
    have he : (fun g => GeneralLinearGroup.map (proj I m) (P g)) = ρ m := funext (hs m)
    rw [he]
    exact (hρ m).1

end NewProof.Local
