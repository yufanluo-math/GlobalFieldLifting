module

public import GlobalProof.Cartier
public import GlobalProof.Support

@[expose] public section


/-! §2. Both finite actions descend to the same restricted quotient. -/
noncomputable section
namespace GlobalProof
open Filter Topology
variable {K V : Type} [Field K] [AddCommGroup V]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "μ" m:max => Additive (rootsOfUnity m (AlgebraicClosure K))

theorem roots_lc (m : ℕ) (x : μ m) :
    IsLocallyConstant (fun g : Γ => rootMap m g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  let y : AlgebraicClosure K := x.toMul.val.val
  have h : ∀ᶠ f : Γ in 𝓝 g, g⁻¹ * f ∈ MulAction.stabilizer Γ y := by
    have ho := (stabilizer_isOpen_of_isIntegral (K:=K) y).preimage
      (continuous_const.mul continuous_id : Continuous (fun f : Γ => g⁻¹ * f))
    exact ho.mem_nhds (show g⁻¹ * g ∈ MulAction.stabilizer Γ y by
      rw [inv_mul_cancel]; exact Subgroup.one_mem _)
  filter_upwards [h] with f hf
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change f y = g y
  change g.symm (f y) = y at hf
  exact g.symm_apply_eq.mp hf

variable {ρ : Gal(AlgebraicClosure K/K) →* Multiplicative (AddAut V)}
  {S : Finset (Prime K)} {p : ℕ}

theorem cartier_lc (hc : IsLocallyConstant ρ) (m : ℕ) [NeZero m] :
    IsLocallyConstant (cartier ρ m) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ t : Γ in 𝓝 g, ∀ x : μ m, rootMap m t x = rootMap m g x :=
    Filter.eventually_all.mpr (fun x => (roots_lc m x).eventually_eq g)
  filter_upwards [hc.eventually_eq g, h] with t he ht
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro f
  apply AddMonoidHom.ext
  intro x
  rw [cartier_apply,cartier_apply,map_inv ρ t,map_inv ρ g,he,ht]

theorem Admissible.pair (hs : Admissible p ρ S) (hp : p.Prime)
    (hc : IsLocallyConstant ρ) (a : ℕ) :
    ∃ (A : Restricted S →* Multiplicative (AddAut V))
      (D : Restricted S →* Multiplicative (AddAut (V →+ μ (p^a)))),
      IsLocallyConstant A ∧ IsLocallyConstant D ∧
      A.comp ((family K).proj S) = ρ ∧
      D.comp ((family K).proj S) = cartier ρ (p^a) := by
  let : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hd := cartier_lc hc (p^a)
  have h1 := supported_iff.mpr hs.2.2
  have h2 := supported_iff.mpr (hs.cartierDual hp a).2.2
  exact ⟨_,_,(family K).descend_lc S ρ hc h1,
    (family K).descend_lc S (cartier ρ (p^a)) hd h2,rfl,rfl⟩

#print axioms roots_lc
#print axioms cartier_lc
#print axioms Admissible.pair
end GlobalProof
end
