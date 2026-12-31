module

public import NewProof.MovingNumberAway
public import NewProof.MovingNumberRoots
public import NewProof.LocalNormalized
public import GroundTheory.LocalFields.UnitsPowers

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Roots of units away from the coefficient prime

The principal unit component has an mth root in the base field.
The remaining root has order prime to the residue characteristic
and hence is fixed by the kernel of the unramified degree.
-/
noncomputable section
namespace NewProof.Moving.Number
open NumberField IsDedekindDomain NewProof.Local
open ValuativeRel GroundTheory.LocalField
open scoped WithZero
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 62000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

theorem unit_part {a : F} (ha : valuation F a = 1) (hm : (m : 𝓀[F]) ≠ 0) :
    ∃ (x y : F), x ≠ 0 ∧ x^m * y = a ∧ y^(Nat.card 𝓀[F] - 1) = 1 := by
  let s : 𝒪[F] := ⟨a,ha.le⟩
  have hs : IsUnit s :=
    (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mpr ha
  let t := teichmuller F (unitsToResidue F hs.unit)
  obtain ⟨w,hw⟩ := unitFiltration_one_le_range_pow hm (unitsMulInvTeichmuller_mem hs.unit)
  have e : w^m * t = hs.unit := by
    rw [show w^m = hs.unit*t⁻¹ from hw,inv_mul_cancel_right]
  let f : 𝒪[F]ˣ →* F := (valuation F).integer.subtype.toMonoidHom.comp (Units.coeHom _)
  refine ⟨f w,f t,?_,?_,?_⟩
  · exact (w.isUnit.map (valuation F).integer.subtype).ne_zero
  · rw [← map_pow,← map_mul,e]
    rfl
  · rw [← map_pow,show t^(Nat.card 𝓀[F] - 1) = 1 from teichmuller_pow_card_sub_one _,map_one]

theorem fix_unit_root {E : Type} [Field E] [Algebra F E] [HasUnramifiedRoots F E]
    {a : F} (ha : valuation F a = 1) (hm : (m : 𝓀[F]) ≠ 0)
    {b : E} (hb : b^m = algebraMap F E a) (g : Gal(E/F))
    (hg : unramifiedDegree F E g = 1) : g b = b := by
  obtain ⟨x,y,hx,e,hy⟩ := unit_part ha hm
  let c := algebraMap F E x
  have hc : c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hx
  have h : (b / c)^m = algebraMap F E y := by
    rw [div_pow,hb,← e,map_mul,map_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hc)]
  have hn : ((Nat.card 𝓀[F] - 1 : ℕ) : 𝓀[F]) ≠ 0 := by
    simpa only [pow_one] using natCast_card_pow_sub_one_ne_zero (K := F) one_ne_zero
  have hu : b / c ∈ unramifiedRoots F E := by
    apply mem_unramifiedRoots_iff.mpr
    refine ⟨m * (Nat.card 𝓀[F] - 1),by rw [Nat.cast_mul]; exact mul_ne_zero hm hn,?_⟩
    rw [pow_mul,h,← map_pow,hy,map_one]
  have hf := (unramifiedDegree_eq_one_iff g).mp hg _ hu
  rw [map_div₀,show g c = c from g.commutes x] at hf
  exact (div_left_inj' hc).mp hf

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem prime_to_residue (v : FinPlace K) (hv : ¬ Above p v) (hm : ∃ k, m = p^k) :
    (m : 𝓀[v.adicCompletion K]) ≠ 0 := by
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.cast_pow]
  apply pow_ne_zero
  intro h
  have hd : p ∣ Nat.card 𝓀[v.adicCompletion K] := by
    let L := 𝓀[v.adicCompletion K]
    let : Fintype L := Fintype.ofFinite L
    have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
    obtain ⟨n,_,e⟩ := FiniteField.card L p
    change p ∣ Nat.card L
    rw [Nat.card_eq_fintype_card,e]
    exact dvd_pow_self p n.ne_zero
  rw [residue_card] at hd
  exact (Fact.out : p.Prime).ne_one ((norm_coprime v hv).eq_one_of_dvd hd)

theorem value_unit (v : FinPlace K) {a : v.adicCompletion K} (ha : a ≠ 0)
    (hv : -WithZero.log (Valued.v a) = 0) : valuation (v.adicCompletion K) a = 1 := by
  have h : Valued.v a = 1 := by
    rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr ha),neg_eq_zero.mp hv,WithZero.exp_zero]
  rw [← map_one (valuation (v.adicCompletion K)),le_antisymm_iff,
    ← Valuation.vle_iff_le,← Valuation.vle_iff_le,
    Valued.v.vle_iff_le,Valued.v.vle_iff_le,map_one,h]
  exact ⟨le_rfl,le_rfl⟩

#print axioms fix_unit_root
#print axioms value_unit
end NewProof.Moving.Number
