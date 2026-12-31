module

public import CompactMatrixPullback
public import CompactFiniteIndexGenerators

@[expose] public section


/-! The finite-level kernel of the compact joint-image pullback is the
product of the actual determinant-one congruence kernel and an external
coordinate kernel. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {O k A X Y ι : Type*} [CommRing O] [CommRing k] [CommRing A]
  [Group X] [Group Y] [Fintype ι] [DecidableEq ι]
  (red : O →+* k) (δ : X →* Oˣ) (J : Subgroup (GL ι k × X))
  (level : O →+* A) (external : X →* Y)

local notation "Γ" => compactMatrixPullback red δ J

abbrev compactMatrixProjectedLevel : Γ →* GL ι A × Y :=
  ((GeneralLinearGroup.map level).prodMap external).comp (Γ).subtype

abbrev compactMatrixProjectedKernel := (compactMatrixProjectedLevel red δ J level external).ker

abbrev compactDetOneCongruence (level : O →+* A) : Subgroup (GL ι O) :=
  (GeneralLinearGroup.map level).ker ⊓ GeneralLinearGroup.det.ker

private def externalCoordinate : X →* GL ι k × X := (1 : X →* GL ι k).prod (MonoidHom.id X)

abbrev compactExternalKernel : Subgroup X := J.comap (externalCoordinate (k := k)) ⊓ external.ker

local notation "N" => compactMatrixProjectedKernel red δ J level external
local notation "B" => compactDetOneCongruence (ι := ι) level
local notation "U" => compactExternalKernel J external

variable (small : A →+* k) (hred : red = small.comp level) (hδ : external.ker ≤ δ.ker)

include hred in
private theorem small_matrix_eq_one (x : GL ι O) (hx : GeneralLinearGroup.map level x = 1) :
    GeneralLinearGroup.map red x = 1 := by
  rw [hred, GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hx, map_one]

def compactMatrixProjectedKernel_equiv : N ≃* (B × U) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with ⟨⟨b, u⟩, bx⟩
    change (GeneralLinearGroup.map level b, external u) = 1 at hx
    have hb := congrArg Prod.fst hx
    have hu := congrArg Prod.snd hx
    have hfd : δ u = 1 := hδ hu
    have hJ := (mem_compactMatrixPullback red δ J _).mp bx
    have hJu : (1, u) ∈ J := by
      rw [← small_matrix_eq_one red level small hred b hb]
      exact hJ.1
    exact (⟨b, ⟨hb, hJ.2.trans hfd⟩⟩, ⟨u, ⟨hJu, hu⟩⟩)
  invFun y := by
    let b := y.1.val
    let u := y.2.val
    have hb := y.1.prop.1
    have hbdet := y.1.prop.2
    have huJ := y.2.prop.1
    have hue := y.2.prop.2
    have hpair : (b, u) ∈ Γ := by
      apply (mem_compactMatrixPullback red δ J _).mpr
      refine ⟨?_, (show GeneralLinearGroup.det b = 1 from hbdet).trans (hδ hue).symm⟩
      rw [small_matrix_eq_one red level small hred b hb]
      exact huJ
    refine ⟨⟨(b, u), hpair⟩, ?_⟩
    change (GeneralLinearGroup.map level b, external u) = 1
    exact Prod.ext hb hue
  left_inv := by
    rintro ⟨⟨⟨b, u⟩, hbu⟩, hker⟩
    rfl
  right_inv := by
    rintro ⟨⟨b, hb⟩, ⟨u, hu⟩⟩
    rfl
  map_mul' := by
    rintro ⟨⟨⟨b₁, u₁⟩, hbu₁⟩, hk₁⟩ ⟨⟨⟨b₂, u₂⟩, hbu₂⟩, hk₂⟩
    rfl

variable [TopologicalSpace O] [IsTopologicalRing O] [TopologicalSpace X]
  [TopologicalSpace A] [TopologicalSpace Y]

omit [IsTopologicalRing O] in
theorem compactMatrixProjectedKernel_isOpen [DiscreteTopology (GL ι A)] [DiscreteTopology Y]
    (hlevel : Continuous (GeneralLinearGroup.map (n := ι) level)) (hext : Continuous external) :
    IsOpen (N : Set Γ) :=
  (isOpen_discrete ({1} : Set (GL ι A × Y))).preimage
    (((hlevel.comp continuous_fst).prodMk (hext.comp continuous_snd)).comp continuous_subtype_val)

omit [TopologicalSpace O] [IsTopologicalRing O] [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace Y] in
theorem compactMatrixProjectedKernel_finiteIndex [Finite (GL ι A)] [Finite Y] :
    Finite ((Γ) ⧸ N) :=
  Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange
    (compactMatrixProjectedLevel red δ J level external)).symm.toEquiv

#print axioms compactMatrixProjectedKernel_equiv
#print axioms compactMatrixProjectedKernel_isOpen
#print axioms compactMatrixProjectedKernel_finiteIndex

end LiftingAudit
