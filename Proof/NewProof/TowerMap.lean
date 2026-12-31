module

public import NewProof.TowerReduction
public import NewProof.LocalSites
public import NewProof.LocalTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transport the chosen low-level representation, including its full
signed determinant, into the coefficient ring of the bootstrap. -/
noncomputable section
namespace NewProof.Tower
open Matrix NewProof.Graded NewProof.Bootstrap NewProof.Mixed IsLocalRing IsDiscreteValuationRing
variable {p r r₀ h d : ℕ} [Fact p.Prime] {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing S] [IsLocalRing S] {π : R} {π₀ : S}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R

open NewProof.Local
variable [TopologicalSpace R] [TopologicalSpace S] [Finite (ResidueField R)]
    [CharP (ResidueField R) p] {G H : Type} [Group G] [Group H]
  {B : Parameters R π p r h} {A : G →* GL ι (ResidueField S)}
  {t : (ResidueField S)ˣ →* Sˣ} {χ : G →* ℤˣ}


structure DeepMap (B : Parameters R π p r h) (S : Type) [CommRing S] [IsLocalRing S]
    [TopologicalSpace S] where
  g : S →+* R
  inj : Function.Injective g
  cont : Continuous g
  ext : ResidueField S ≃+* ResidueField R
  res : ∀ x, residue R (g x) = ext (residue S x)
  kills : maximalIdeal S ≤ RingHom.ker ((proj 𝔪 h).comp g)

namespace DeepMap
variable (M : DeepMap B S)

def high (M : DeepMap B S) (A : G →* GL ι (ResidueField S)) :
    G →* GL ι κ := (GeneralLinearGroup.map M.ext.toRingHom).comp A

def values (M : DeepMap B S) (t : (ResidueField S)ˣ →* Sˣ) :
    ((κˣ × ℤˣ) × (ZMod (p^r))ˣ) →* Rˣ :=
  (Trunc.umap M.g).comp ((detValues t).comp
    (((Trunc.umap M.ext.symm.toRingHom).prodMap (MonoidHom.id ℤˣ)).comp (MonoidHom.fst _ _)))

variable {Y : Type} [Group Y]

omit [Fact p.Prime] [Finite (ResidueField R)] [CharP (ResidueField R) p] in
theorem values_apply (cy : G →* (ZMod (p^r))ˣ) (x : G) :
    M.values t ((detSource (M.high A) χ).prod cy x) =
      Trunc.umap M.g (signedDet A t χ x) := by
  have eq : Trunc.umap M.ext.symm.toRingHom (GeneralLinearGroup.det (M.high A x)) =
      GeneralLinearGroup.det (A x) := by
    rw [high,MonoidHom.comp_apply,GeneralLinearGroup.map_det]
    apply Units.ext
    exact M.ext.symm_apply_apply _
  change Trunc.umap M.g (t (Trunc.umap M.ext.symm.toRingHom (GeneralLinearGroup.det
    (M.high A x))) * signCast S (χ x)) = _
  rw [eq]; rfl

theorem mod_unit (u : Sˣ) :
    Trunc.umap (proj 𝔪 h) (Trunc.umap M.g u) =
      Trunc.umap B.const (Trunc.umap M.ext.toRingHom (reduceUnit S u)) :=
  Units.ext (constant B M.g M.ext M.res M.kills u.val)

theorem mod_matrix (U : GL ι S) :
    GeneralLinearGroup.map (proj 𝔪 h) (GeneralLinearGroup.map M.g U) =
      GeneralLinearGroup.map B.const
        (GeneralLinearGroup.map M.ext.toRingHom (GeneralLinearGroup.map (residue S) U)) :=
  Units.ext (Matrix.ext fun _ _ => constant B M.g M.ext M.res M.kills _)

theorem values_det [CharP (ResidueField S) p]
    (ht : ∀ x, residue S (t x).val = x.val) (hχ : p ≠ 2 → χ = 1)
    (cy : G →* (ZMod (p^r))ˣ) (x : G) :
    Trunc.umap (proj 𝔪 h) (M.values t ((detSource (M.high A) χ).prod cy x)) =
      GeneralLinearGroup.det (GeneralLinearGroup.map B.const (M.high A x)) := by
  rw [values_apply,mod_unit,signedDet_reduces A ht hχ,GeneralLinearGroup.map_det,
    high,MonoidHom.comp_apply,GeneralLinearGroup.map_det]
  rfl

variable [TopologicalSpace H] {v : H →* G} {U : H →* GL ι S}

theorem integral (hi : IsAdic 𝔪) (hu : LiftAt A (signedDet A t χ) v U)
    (cy : G →* (ZMod (p^r))ˣ) :
    Integral ((GeneralLinearGroup.map B.const).comp ((M.high A).comp v))
      (((M.values t).comp ((detSource (M.high A) χ).prod cy)).comp v)
      ((GeneralLinearGroup.map M.g).comp U) := by
  have hh := hu.extend M.g M.cont M.ext.toRingHom (RingHom.ext M.res)
  refine ⟨fun g => ⟨?_,?_⟩,hh.locallyConstant hi⟩
  · rw [MonoidHom.comp_apply,mod_matrix,hu.red]; rfl
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,values_apply]
    exact hh.det g

#print axioms integral
#print axioms values_det
end DeepMap
end NewProof.Tower
end
