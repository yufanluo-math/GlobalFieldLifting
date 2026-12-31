module

public import GlobalProof.CGPlaces
public import GroundTheory.LocalFields.ExistsUnitFiltrationUnitsLeRangeNormUnits

@[expose] public section


/-! Normalized orders agree across a dense embedding into a complete
local field which induces the given valuation ring. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.LocalField GroundTheory.FunctionField ValuativeRel Topology
set_option maxRecDepth 10500
set_option maxHeartbeats 1500000

section
variable (k : Type) [Field k] [Finite k] (K : Type) [Field K] [Algebra k K]

def placesEquiv : FinPrime K ≃ Place k K where
  toFun := intrinsicPrime k
  invFun v := ⟨v.ring,v.ne_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {K : Type} [Field K]

theorem dense_uniformizer (f : K →+* F) (hf : DenseRange f) :
    ∃ y : K, y ≠ 0 ∧ ord (f y) = 1 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let t : F := π.val
  have ht : t ≠ 0 := (uniformizerUnit hπ).ne_zero
  have ho : IsOpen {z : F | valuation F (z-t) < valuation F t} :=
    (isOpen_setOf_valuation_lt (K:=F)).preimage (continuous_id.sub continuous_const)
  have hm : t ∈ {z : F | valuation F (z-t) < valuation F t} := by
    change valuation F (t-t) < valuation F t
    rw [sub_self,map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm ((valuation F).ne_zero_iff.mpr ht))
  obtain ⟨y,hy⟩ := hf.exists_mem_open ho ⟨t,hm⟩
  have he : normalizedValuation F (f y) = normalizedValuation F t :=
    normalizedValuation_eq_iff.mpr (Valuation.map_eq_of_sub_lt _ hy)
  have hn : ord (f y) = 1 := by
    unfold ord
    rw [he]
    exact ord_uniformizer hπ
  refine ⟨y,?_,hn⟩
  rintro rfl
  simp at hn

variable {k : Type} [Field k] [Algebra k K] [IsFunctionField k K]

theorem ord_compare (v : Place k K) (f : K →+* F)
    (hc : (valuation F).valuationSubring.comap f = v.ring)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ord x ≤ v.ord y ↔ ord (f x) ≤ ord (f y) := by
  have nz (z : K) (h : z ≠ 0) : f z ≠ 0 := (map_ne_zero f).mpr h
  have hnn (z : K) (h : z ≠ 0) : 0 ≤ v.ord z ↔ 0 ≤ ord (f z) := by
    rw [v.ord_nonneg_iff h,← hc]
    change valuation F (f z) ≤ 1 ↔ _
    rw [← map_one (valuation F),← normalizedValuation_le_iff,map_one,
      normalizedValuation_eq_exp_ord (nz z h),← WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  have he := hnn (y/x) (div_ne_zero hy hx)
  rw [v.ord_div hy hx,div_eq_mul_inv,map_mul,map_inv₀,ord_mul (nz y hy) (inv_ne_zero (nz x hx)),
    ← zpow_neg_one,ord_zpow (nz x hx)] at he
  omega

theorem ord_dense (v : Place k K) (f : K →+* F) (hf : DenseRange f)
    (hc : (valuation F).valuationSubring.comap f = v.ring) (x : K) :
    ord (f x) = v.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  have hp (z : K) (h : z ≠ 0) : 0 < v.ord z ↔ 0 < ord (f z) := by
    have he := (ord_compare v f hc h one_ne_zero).not
    have h1 : ord (1:F) = 0 := by simp [ord]
    rw [map_one,h1,v.ord_one,not_le,not_le] at he
    exact he
  obtain ⟨π,hπ⟩ := v.exists_ord_eq_one
  have hn : π ≠ 0 := by rintro rfl; simp at hπ
  obtain ⟨y,hy,hy'⟩ := dense_uniformizer f hf
  have hy1 := (hp y hy).mpr (by omega)
  have hl := (ord_compare v f hc hn hy).mp (by omega)
  have hp1 := (hp π hn).mp (by omega)
  have hfp : ord (f π) = 1 := by omega
  let n := v.ord x
  have hv (i : ℤ) : v.ord (π^i) = i := by
    cases i with
    | ofNat j => simp [v.ord_pow,hπ]
    | negSucc j => rw [zpow_negSucc,v.ord_inv,v.ord_pow,hπ]; simp; omega
  have eq : ord (f x) = ord (f (π^n)) :=
    le_antisymm ((ord_compare v f hc hx (zpow_ne_zero _ hn)).mp (hv n).ge)
      ((ord_compare v f hc (zpow_ne_zero _ hn) hx).mp (hv n).le)
  rw [eq,map_zpow₀,ord_zpow ((map_ne_zero f).mpr hn),hfp,mul_one]

#print axioms ord_dense
end GlobalProof.FF.Brauer
end
