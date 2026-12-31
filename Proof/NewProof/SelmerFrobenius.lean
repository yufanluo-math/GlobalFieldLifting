module

public import NewProof.SelmerFixedSeed
public import NewProof.SelmerTameKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Frobenius on the literal ramification quotients

Chebotarev is stated for finite locally constant images of the
original group. It supplies an actual prolongation. A provisional
local map at an unused place can then be adjusted by conjugation.
-/
noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {Γ Place : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {S₀ S : Finset Place} {p : ℕ} [Fact p.Prime]

namespace Places
variable (X : Places Γ L)

omit [∀ v, IsTopologicalGroup (L v)] in
theorem conjugate (S : Finset Place) (v : Place) (g g' : Γ) (z : L v) :
    X.localMap S v g' z =
      X.proj S (g' * g⁻¹) * X.localMap S v g z * (X.proj S (g' * g⁻¹))⁻¹ := by
  rw [X.local_apply,X.local_apply,map_mul,map_inv,_root_.mul_inv_rev,inv_inv]
  group

/-- The standard tame presentation and Chebotarev, with an arbitrary
finite exclusion containing the bad primes. -/
structure Arithmetic (S₀ : Finset Place) (χ : Γ →* ℤ_[p]ˣ) where
  norm : Place → ℕ
  model : ∀ v ∉ S₀, Presentation (X.inertia v) p (norm v)
  norm_eq : ∀ v, ∀ h : v ∉ S₀, (χ (X.loc v (model v h).φ)).val = (norm v : ℤ_[p])
  chebotarev : ∀ (S : Finset Place) (h : S₀ ⊆ S), ∀ (E : Type) [Group E] [Finite E]
    (f : Γ →* E), IsLocallyConstant f → ∀ x, ∃ v, ∃ hv : v ∉ S, ∃ g : Γ,
      f (g * X.loc v (model v (mt (@h v) hv)).φ * g⁻¹) = f x

end Places

namespace Triples.Setup.FixedSeed
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {X : Places Γ L} (F : A.FixedSeed X S₀) (B : X.Arithmetic S₀ F.data.seed.u)

abbrev restrictions (X : Places Γ L) (S : Finset Place) (η : Place → Γ) : ∀ v, L v →* X.group S :=
  fun v => X.localMap S v (η v)

def frobenius (h : S₀ ⊆ S) (η : Place → Γ) :
    (F.onSupport h).Frobenius S (restrictions X S η) where
  norm := B.norm
  atPrime v φ := ∃ hv : v ∉ S₀, ∃ g : Γ, X.localMap S v g (B.model v hv).φ = φ
  cyclotomic := by
    rintro v _ _ ⟨hv,g,rfl⟩
    change (F.data.seed.u (g * X.loc v (B.model v hv).φ * g⁻¹)).val = _
    rw [map_mul,map_mul,map_inv,mul_comm (F.data.seed.u g),mul_inv_cancel_right,B.norm_eq]
  unramified := by
    rintro v hv _ ⟨hv₀,g,rfl⟩ z
    let f := (F.onSupport h).q.comp (X.localMap S v g)
    have lc : IsLocallyConstant f := (F.onSupport h).hq.comp_continuous (X.local_cont S v g)
    have kill : X.inertia v ≤ f.ker := by
      intro x hx
      change (F.onSupport h).q (X.localMap S v g x) = 1
      rw [X.local_kill S v hv g x hx,map_one]
    obtain ⟨m,hm⟩ := (B.model v hv₀).powers f lc kill z
    refine ⟨X.proj S (η v * g⁻¹),m,?_⟩
    change (F.onSupport h).q (X.localMap S v (η v) z) = _
    rw [X.conjugate S v g,map_mul,map_mul,map_inv]
    exact congrArg (fun y => _ * y * _) hm
  chebotarev := by
    intro E _ _ f lc x
    obtain ⟨x,rfl⟩ := (X.quotient S).surjective x
    obtain ⟨v,hv,g,eq⟩ := B.chebotarev S h E (f.comp (X.proj S))
      (lc.comp_continuous (X.quotient S).continuous) x
    exact ⟨v,hv,_,⟨mt (@h v) hv,g,rfl⟩,eq⟩

#print axioms frobenius
end Triples.Setup.FixedSeed
end NewProof.Selmer
