module

public import Unconditional.ExtensionPrimes
public import GlobalProof.Prolong

@[expose] public section


/-!
# Restriction of decomposition and inertia groups

Membership is tested on the valuation ring and its residue field.
This makes transport through a change of algebraic closure explicit.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open IsLocalRing
open scoped Pointwise
set_option maxHeartbeats 1450000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 145000
set_option Elab.async false

variable {K : Type} [Field K] {E : IntermediateField K (AlgebraicClosure K)}
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Λ" => Gal(AlgebraicClosure E/E)

theorem decomp_iff (a : Point K) (g : Γ) :
    g ∈ D a ↔ ∀ x : Ω, g x ∈ a.w ↔ x ∈ a.w := by
  change g • a.w = a.w ↔ _
  constructor
  · intro h x
    have e : g x ∈ g • a.w ↔ x ∈ a.w := by
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change g.symm (g x) ∈ a.w ↔ _
      rw [AlgEquiv.symm_apply_apply]
    rwa [h] at e
  intro h
  apply ValuationSubring.ext
  intro x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change g.symm x ∈ a.w ↔ _
  rw [← h (g.symm x),AlgEquiv.apply_symm_apply]

theorem inertia_iff (a : Point K) (g : D a) :
    g ∈ I a ↔ ∀ x ∈ a.w, g.val x - x ∈ a.w.nonunits := by
  change MulSemiringAction.toRingAut (D a) (ResidueField a.w) g = 1 ↔ _
  have eq (x : a.w) : g • residue a.w x = residue a.w x ↔
      g.val x - (x : Ω) ∈ a.w.nonunits := by
    rw [← ResidueField.residue_smul,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  constructor
  · exact fun h x hx => (eq ⟨x,hx⟩).mp (DFunLike.congr_fun h _)
  intro h
  apply DFunLike.ext
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  exact (eq x).mpr (h x x.property)

variable {a : Point K} {b : Point E} (e : Link a b)

include e in
theorem Link.decomp (g : Λ) : up E g ∈ D a ↔ g ∈ D b := by
  rw [decomp_iff,decomp_iff]
  constructor
  · intro h x
    rw [← e,← e,← up_bridge,h]
  intro h x
  obtain ⟨y,rfl⟩ := (bridge E).surjective x
  rw [up_bridge,e,e,h]

include e in
theorem Link.small (x : AlgebraicClosure E) :
    bridge E x ∈ a.w.nonunits ↔ x ∈ b.w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or,ValuationSubring.mem_nonunits_iff_or,
    ← map_inv₀,e,map_eq_zero_iff _ (bridge E).injective]

def Link.localMap : D b →* D a :=
  ((up E).comp (D b).subtype).codRestrict (D a) (fun g => (e.decomp g.val).mpr g.property)

theorem Link.localMap_continuous : Continuous e.localMap :=
  ((up_continuous E).comp continuous_subtype_val).subtype_mk _

theorem Link.inertia (g : D b) : e.localMap g ∈ I a ↔ g ∈ I b := by
  rw [inertia_iff,inertia_iff]
  change (∀ x ∈ a.w, up E g.val x - x ∈ a.w.nonunits) ↔ _
  constructor
  · intro h x hx
    have he := h (bridge E x) ((e x).mpr hx)
    rwa [up_bridge,← map_sub,e.small] at he
  intro h x hx
  obtain ⟨y,rfl⟩ := (bridge E).surjective x
  rw [up_bridge,← map_sub,e.small]
  exact h y ((e y).mp hx)

include e in
theorem Link.image (g : Λ) : up E g ∈ imageI a ↔ g ∈ imageI b := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hg : g ∈ D b := (e.decomp g).mp (he ▸ x.property)
    have eq : e.localMap ⟨g,hg⟩ = x := Subtype.ext he.symm
    exact ⟨⟨g,hg⟩,(e.inertia _).mp (eq.symm ▸ hx),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e.localMap x,(e.inertia _).mpr hx,rfl⟩

theorem kill_any {S : Finset (FinPrime K)} (a : Point K) (hv : a.v ∉ S)
    (g : Γ) (hg : g ∈ imageI a) : (places K).proj S g = 1 := by
  obtain ⟨x,hx,rfl⟩ := hg
  obtain ⟨t,ht⟩ := transitive K a (base a.v) rfl
  have he := (places K).kill S a.v hv (conj ht x) ((conj_inertia ht x).mpr hx)
  change (places K).proj S (t*x.val*t⁻¹) = 1 at he
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

#print axioms Link.image
#print axioms kill_any
end GlobalProof.FF.Extension
end
