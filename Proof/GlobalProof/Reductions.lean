module

public import GlobalProof.Prolong
public import GlobalProof.Descent
public import GlobalProof.Conclusion
public import NewProof.LocalCycle
public import Mathlib.RingTheory.AdicCompletion.Topology

@[expose] public section


/-!
# A single quotient for the entire integral representation

The ramification condition on every prolongation agrees with the
definition using one prolongation and the closed normal subgroup.
All the truncations are locally constant on the same quotient and
commute with every transition map.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix IsLocalRing NewProof.Graded
open scoped MatrixGroups
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {K R H : Type} [Field K] [Group H] {n : ℕ}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

theorem support_all {S : Finset (FinPrime K)} {U : Γ →* H} :
    (Y).Supported S U ↔ ∀ v ∉ S, Unramified U v := by
  constructor
  · intro h v hv w hw x hx
    let b : Point K := ⟨v,w,hw⟩
    obtain ⟨g,hg⟩ := transitive K (base v) b rfl
    obtain ⟨y,rfl⟩ := conj_surj hg x
    have hu : U y.val = 1 := h v hv y ((conj_inertia hg y).mp hx)
    change U (g * y.val * g⁻¹) = 1
    rw [map_mul,map_mul,map_inv,hu,mul_one,mul_inv_cancel]
  · exact fun h v hv x hx => h v hv (base v).w (base v).liesOver x hx

variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
local notation "𝔪" => maximalIdeal R
local notation "π[" m "]" => GeneralLinearGroup.map (proj (maximalIdeal R) m)

def Compatible (S : Finset (FinPrime K)) (U : (Y).group S →* GL (Fin n) R) : Prop :=
  ∃ P : ∀ m : ℕ, (Y).group S →* GL (Fin n) (trunc 𝔪 m),
    (∀ m, IsLocallyConstant (P m)) ∧ (∀ m g, P m g = π[m] (U g)) ∧
    ∀ i j : ℕ, ∀ h : i ≤ j, ∀ g,
      GeneralLinearGroup.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right h : 𝔪^j ≤ 𝔪^i))
        (P j g) = P i g

theorem compatible_reductions {S : Finset (FinPrime K)}
    (U : (Y).group S →* GL (Fin n) R) (hu : Continuous U)
    (hi : IsAdic 𝔪) : Compatible S U := by
  refine ⟨fun m => (π[m]).comp U,?_,fun _ _ => rfl,?_⟩
  · intro m
    obtain ⟨ϖ,hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have he := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    rw [he] at hi ⊢
    exact NewProof.Local.lc_modRep hi m hu
  · intro i j h g
    rfl

theorem descend_integral (S : Finset (FinPrime K)) (ρ : Γ →* GL (Fin n) R)
    (h : ∀ v ∉ S, Unramified ρ v) (hc : Continuous ρ) (hi : IsAdic 𝔪)
    (_ha : IsAdicComplete 𝔪 R) :
    ∃ U : (Y).group S →* GL (Fin n) R,
      U.comp ((Y).proj S) = ρ ∧ Continuous U ∧ Compatible S U := by
  let : T2Space R := hi.isHausdorff_iff.mp (by infer_instance)
  have hs := support_all.mpr h
  have closed : IsClosed (ρ.ker : Set Γ) := isClosed_eq hc continuous_const
  let U := (Y).descend S ρ closed hs
  have hu : Continuous U := (Y).descend_cont S ρ closed hc hs
  exact ⟨U,MonoidHom.ext ((Y).descend_proj S ρ closed hs),hu,compatible_reductions U hu hi⟩

#print axioms support_all
#print axioms compatible_reductions
#print axioms descend_integral
end GlobalProof.FF
end
