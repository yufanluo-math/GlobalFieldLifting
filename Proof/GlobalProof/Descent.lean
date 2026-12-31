module

public import GlobalProof.Conjugation
public import NewProof.TemporaryNumberQuotient
public import NewProof.TemporaryQuotientLaws

@[expose] public section


/-!
# One quotient for the two compact duality arguments

All prolongations test the support of a cochain. The closed normal
subgroup defining the quotient uses only one prolongation of each prime.
-/
noncomputable section
namespace GlobalProof.FF.Frame
open scoped Pointwise
open NewProof NewProof.Temporary.PT NewProof.Inertia
set_option maxHeartbeats 780000
variable {K : Type} [Field K] (M : Frame K)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

theorem kernel_periods {S : Finset (FinPrime K)} {Z : Type} {f : Γ → Z}
    (hf : IsLocallyConstant f) (hs : Supported₁ M.sites S f) :
    (Y).kernel S ≤ periods f := by
  apply (Y).minimal S (periods_closed hf)
  intro v hv a ha x y
  let b := (base v).translate y⁻¹
  have e : y⁻¹ • (base v).w = b.w := rfl
  have h := hs (b,0) hv _ ⟨conj e a,(conj_inertia e a).mpr ha,rfl⟩ (x*y)
  change f (x * y * (y⁻¹ * a.val * (y⁻¹)⁻¹)) = f (x*y) at h
  rw [inv_inv,show x*y*(y⁻¹*a.val*y) = x*a.val*y by group] at h
  exact h

theorem site_support (T : Transitive K) {E : Type} [Group E] {S : Finset (FinPrime K)}
    {U : Γ →* E} (h : (Y).Supported S U) : M.sites.Supported S U := by
  rintro b hv _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg⟩ := T (base b.1.v) b.1 rfl
  obtain ⟨y,rfl⟩ := conj_surj hg x
  have hu : U y.val = 1 := h b.1.v hv y ((conj_inertia hg y).mp hx)
  change U (g * y.val * g⁻¹) = 1
  rw [map_mul,map_mul,map_inv,hu,mul_one,mul_inv_cancel]

theorem byInertia (T : Transitive K) (S : Finset (FinPrime K)) :
    ByInertia M.sites S ((Y).proj S) := by
  refine ⟨(Y).quotient S, QuotientGroup.isOpenMap_coe,
    M.site_support T ((Y).kill S),?_⟩
  intro Z f hf hs x y h
  have b : x⁻¹*y ∈ (Y).kernel S := QuotientGroup.eq.mp h
  have hp : ∀ a b, f (a*(x⁻¹*y)*b) = f (a*b) := M.kernel_periods hf hs b
  simpa only [mul_inv_cancel_left,mul_one] using (hp x 1).symm

#print axioms kernel_periods
#print axioms site_support
#print axioms byInertia
end GlobalProof.FF.Frame
end
