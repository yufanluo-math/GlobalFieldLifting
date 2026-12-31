module

public import NewProof.LocalTameDense
public import NewProof.SelmerPrimaryPrime
public import GroundTheory.LocalFields.WildInertia
public import GroundTheory.ProfiniteCohomology.LocalClassFormationAlt

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Wild inertia is pro-residue-characteristic. In each finite
quotient it lies inside a Sylow subgroup, because the fixed field
of the inverse image has degree prime to the residue characteristic
and hence lies in the maximal tame extension. -/
noncomputable section
namespace NewProof.Local
open GroundTheory.LocalField GroundTheory.ProfCoh ValuativeRel InfiniteGalois IntermediateField
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω

theorem wild_le_prime_index (U : OpenSubgroup G)
    (h : ¬ (ringChar 𝓀[F]) ∣ (U : Subgroup G).index) : W ≤ (U : Subgroup G) := by
  let L := fixedField (U : Subgroup G)
  have c : (Module.finrank F L).Coprime (ringChar 𝓀[F]) := by
    rw [← show (U : Subgroup G).index = Module.finrank F L from index_openSubgroup U]
    exact ((CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])).coprime_iff_not_dvd.mpr h).symm
  have ht : IsTameSubextension L := by
    refine ⟨inferInstance,fun _ _ _ _ => Nat.Coprime.of_dvd_left ?_ c⟩
    exact ⟨residueDegree F L,(ramificationIndex_mul_residueDegree F L).symm⟩
  have hle : W ≤ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone ht.le_tameExtension
  exact (fixingSubgroup_fixedField_openSubgroup U) ▸ hle

theorem wild_primary {E : Type} [Group E] (A : W →* E) (ha : IsLocallyConstant A)
    (x : W) : ∃ n : ℕ, A x ^ ((Nat.card 𝓀[F])^n) = 1 := by
  let : Fact ((ringChar 𝓀[F])).Prime := ⟨CharP.char_is_prime 𝓀[F] _⟩
  obtain ⟨U,hu⟩ := Selmer.Primary.open_subgroup A ha
  let V : Subgroup G := U
  let : V.Normal := U.isNormal'
  let : Finite (G ⧸ V) := V.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  let S : Sylow (ringChar 𝓀[F]) (G ⧸ V) := default
  let B := QuotientGroup.mk' V
  let L : OpenSubgroup G := ⟨(S : Subgroup (G ⧸ V)).comap B,
    TameWords.lc_quotient U.toOpenSubgroup.isOpen (S:Set (G ⧸ V))⟩
  have hL : ¬ (ringChar 𝓀[F]) ∣ (L : Subgroup G).index := by
    change ¬ (ringChar 𝓀[F]) ∣ ((S : Subgroup (G ⧸ V)).comap B).index
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective V)]
    exact S.not_dvd_index
  have hS : B x.val ∈ S := wild_le_prime_index L hL x.property
  obtain ⟨n,hn⟩ := S.isPGroup' ⟨B x.val,hS⟩
  have hv : (x^((ringChar 𝓀[F])^n):W).val ∈ U := by
    apply (QuotientGroup.eq_one_iff (N:=V) _).mp
    change B (x.val^((ringChar 𝓀[F])^n)) = 1
    rw [map_pow]
    exact congrArg Subtype.val hn
  have hax : (A x)^((ringChar 𝓀[F])^n) = 1 := by rw [← map_pow]; exact hu _ hv
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  obtain ⟨r,_,hr⟩ := FiniteField.card 𝓀[F] (ringChar 𝓀[F])
  have dvd : (ringChar 𝓀[F]) ∣ Nat.card 𝓀[F] := by
    rw [Nat.card_eq_fintype_card,hr]
    exact dvd_pow_self _ r.property.ne'
  obtain ⟨m,hm⟩ := pow_dvd_pow_of_dvd dvd n
  exact ⟨n,by rw [hm,pow_mul,hax,one_pow]⟩

#print axioms wild_primary
end NewProof.Local
