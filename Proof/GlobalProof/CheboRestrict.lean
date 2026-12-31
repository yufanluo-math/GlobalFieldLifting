module

public import GlobalProof.CheboQuotient
public import GlobalProof.Conjugation
public import GlobalProof.ProlongTest
public import GlobalProof.Finiteness

@[expose] public section


/-!
# The finite-extension form of Chebotarev

The literature input only concerns finite Galois extensions. We ask for
infinitely many primes with the Frobenius congruence on the finite field
extension. We do not assume any compatibility of lifts of Frobenius or an
inertia assertion at the level of an algebraic closure.
-/
noncomputable section
namespace GlobalProof.FF
open IsLocalRing
open scoped Classical
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

/-- The qualitative consequence of Rosen, Theorem 9.13A.
The degree is unrestricted. The extension may increase the constant field.
We retain just the Frobenius congruence from the unramified primes. -/
def Rosen913A (K : Type) [Field K] : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ : Gal(E/K)), Set.Infinite {v : FinPrime K |
      ∃ w : ValuationSubring E, w.comap (algebraMap K E) = v.val ∧
        ∃ h : Gal(E/K), ∀ x ∈ w, (h * σ * h⁻¹) x - x ^ norm v ∈ w.nonunits}

namespace Chebo

theorem prolong {E L : Type} [Field E] [Field L] [Algebra E L] (v : ValuationSubring E) :
    ∃ w : ValuationSubring L, w.comap (algebraMap E L) = v := by
  let i := algebraMap E L
  let f := i.comp v.subtype
  obtain ⟨w, hw, loc⟩ := IsLocalRing.exists_factor_valuationRing f
  let j := f.codRestrict w.toSubring hw
  let _ : IsLocalHom j := loc
  refine ⟨w, le_antisymm ?_ (fun x hx => hw ⟨x,hx⟩)⟩
  intro x hx
  by_contra h
  have h0 : x ≠ 0 := by rintro rfl; exact h (zero_mem _)
  let z : v := ⟨x⁻¹, (v.mem_or_inv_mem x).resolve_left h⟩
  have hu : IsUnit z := by
    apply IsUnit.of_map j
    let c : w.toSubring := ⟨i x,hx⟩
    have e : j z * c = 1 := by
      apply Subtype.ext
      change i x⁻¹ * i x = 1
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    exact ⟨⟨j z,c,e,(mul_comm c (j z)).trans e⟩,rfl⟩
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have e : x⁻¹ * y.val = 1 := by
    change v.subtype z * v.subtype y = 1
    rw [← map_mul, hy, map_one]
  have he : y.val = x := mul_left_cancel₀ (inv_ne_zero h0) (e.trans (inv_mul_cancel₀ h0).symm)
  exact h (he ▸ y.property)

theorem restrict_frob {a : Point K} {y : D a} (hy : ArithmeticFrobenius a y)
    {E : IntermediateField K Ω} [Normal K E] {w : ValuationSubring E}
    (hw : a.w.comap (algebraMap E Ω) = w) (x : E) (hx : x ∈ w) :
    (y.val.restrictNormal E) x - x ^ norm a.v ∈ w.nonunits := by
  let z : a.w := ⟨algebraMap E Ω x,show x ∈ a.w.comap (algebraMap E Ω) from hw.symm ▸ hx⟩
  have small : y • z - z ^ norm a.v ∈ maximalIdeal a.w := by
    rw [← residue_eq_zero_iff,map_sub,map_pow,ResidueField.residue_smul,hy,sub_self]
  rw [← hw,Prolong.small_comap,map_sub,map_pow,AlgEquiv.restrictNormal_commutes]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr small

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
include F

/-- Distinct automorphisms of the finite extension induce distinct maps
on integral elements modulo every prolongation away from finitely many
primes. We prove this directly by discarding poles of finitely many
elements and of their nonzero differences inverted. -/
theorem separate (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ T : Set (FinPrime K), T.Finite ∧ ∀ v ∉ T, ∀ w : ValuationSubring E,
      w.comap (algebraMap K E) = v.val → ∀ σ τ : Gal(E/K),
      (∀ x ∈ w, σ x - τ x ∈ w.nonunits) → σ = τ := by
  let bad (σ τ : Gal(E/K)) := {v : FinPrime K | σ ≠ τ ∧
    ∃ w : ValuationSubring E, w.comap (algebraMap K E) = v.val ∧
      ∀ x ∈ w, σ x - τ x ∈ w.nonunits}
  have fin (σ τ : Gal(E/K)) : (bad σ τ).Finite := by
    by_cases he : σ = τ
    · exact Set.finite_empty.subset (fun _ h => (h.1 he).elim)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (σ : E → E) ≠ τ from
      fun h => he (DFunLike.coe_injective h))
    let i := algebraMap E Ω
    refine ((finite_polesAbove F (i x)).union
      (finite_polesAbove F (i ((σ x - τ x)⁻¹)))).subset ?_
    rintro v ⟨_,w,hw,hcon⟩
    obtain ⟨W,hW⟩ := prolong (L:=Ω) w
    have hOver : W.comap (algebraMap K Ω) = v.val := by
      rw [← hw,← hW,ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq K E Ω]
    have pole (z : E) (hz : z ∉ w) : v ∈ polesAbove (i z) :=
      ⟨W,hOver,fun h => hz (show z ∈ w by rw [← hW]; exact h)⟩
    by_cases hm : x ∈ w
    · exact .inr (pole _ ((w.mem_nonunits_iff_or.mp (hcon x hm)).resolve_left
        (sub_ne_zero.mpr hx)))
    · exact .inl (pole x hm)
  refine ⟨⋃ σ, ⋃ τ, bad σ τ, Set.finite_iUnion (fun σ => Set.finite_iUnion (fin σ)),?_⟩
  intro v hv w hw σ τ h
  by_contra he
  exact hv (Set.mem_iUnion.mpr ⟨σ,Set.mem_iUnion.mpr ⟨τ,he,w,hw,h⟩⟩)

theorem classes (C : Rosen913A K)
    (φ : ∀ a : Point K, ∃ y : D a, ArithmeticFrobenius a y) : FrobeniusClasses K := by
  intro A _ _ f hf x S
  obtain ⟨E,fd,ga,fac⟩ := cut_out hf
  obtain ⟨T,ft,sep⟩ := separate F E
  have hExc := (S.finite_toSet.union ft).union (GlobalProof.finite_ramification_lc F hf)
  obtain ⟨v,⟨w,hw,h,hfrob⟩,hv⟩ := (C E (x.restrictNormal E)).exists_notMem_finite hExc
  obtain ⟨W,hW⟩ := prolong (L:=Ω) w
  have hOver : W.comap (algebraMap K Ω) = v.val := by
    rw [← hw,← hW,ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq K E Ω]
  let a : Point K := ⟨v,W,hOver⟩
  have un : GlobalProof.Unramified f v := by
    by_contra hn
    exact hv (.inr hn)
  obtain ⟨y,hy⟩ := φ a
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective Ω h
  have hyE : h * x.restrictNormal E * h⁻¹ = y.val.restrictNormal E := by
    apply sep v (fun he => hv (.inl (.inr he))) w hw
    intro z hz
    rw [← sub_sub_sub_cancel_right _ _ (z ^ norm v)]
    exact sub_mem (hfrob z hz) (restrict_frob hy (E:=E) hW z hz)
  refine ⟨a, fun ha => hv (.inl (.inl ha)), un W hOver, y,hy,g⁻¹,fac _ _ ?_⟩
  change AlgEquiv.restrictNormalHom E (g⁻¹*y.val*(g⁻¹)⁻¹) = _
  rw [inv_inv,map_mul,map_mul,map_inv,hg]
  change h⁻¹ * y.val.restrictNormal E * h = _
  rw [← hyE,← mul_assoc,inv_mul_cancel_left, mul_assoc,inv_mul_cancel,mul_one]

end Chebo

theorem Frame.frobeniusClasses (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (M : Frame K) (C : Rosen913A K) : FrobeniusClasses K :=
  Chebo.classes F C (fun a => ⟨M.φ a,M.frobenius a⟩)

#print axioms Frame.frobeniusClasses
end GlobalProof.FF
end
