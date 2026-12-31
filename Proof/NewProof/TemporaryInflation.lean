module

public import NewProof.TemporaryCartier

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Inflation identifies the supported dual classes with actual H¹
for the quotient by outside inertia. -/
noncomputable section
namespace NewProof.Temporary.PT.ByInertia
open Inertia
variable {G P B Γ Q M : Type} [Group G] [TopologicalSpace G] [Group Γ]
    [Group Q] [TopologicalSpace Q] {X : Sites G P B} {S : Finset P} {π : G →* Q}
    {m : ℕ} [AddCommGroup M] [Module (ZMod m) M]
    {σ : Q →* Γ} {χ : Γ →* (ZMod m)ˣ} {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
    (H : ByInertia X S π) (lc : IsLocallyConstant σ)
local notation "A" => ZMod m
local notation "D" => cartier σ ρ χ lc
local notation "Y" => dualH1 X (σ.comp π) ρ χ S
local notation "B₁" => dualBoundaries X (σ.comp π) ρ χ S

set_option maxHeartbeats 160000

def quotientEquiv {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (N : Submodule R U) (L : Submodule R V)
    (f : U →ₗ[R] V) (hs : Function.Surjective f) (he : ∀ x, f x ∈ L ↔ N.mkQ x = 0) :
    (U ⧸ N) ≃ₗ[R] (V ⧸ L) := by
  let F : U ⧸ N →ₗ[R] V ⧸ L := N.liftQ (L.mkQ.comp f) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero L).mpr
      ((he x).mpr ((Submodule.Quotient.mk_eq_zero N).mpr hx)))
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨u,rfl⟩ := N.mkQ_surjective x
    intro hx
    exact (he u).mp ((Submodule.Quotient.mk_eq_zero L).mp hx)
  · intro x
    obtain ⟨v,rfl⟩ := L.mkQ_surjective x
    obtain ⟨u,rfl⟩ := hs v
    exact ⟨N.mkQ u,rfl⟩

def actionEquiv {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (T : Selmer.Action R Q) (L : Submodule R V) (f : T.cycles →ₗ[R] V)
    (surj : Function.Surjective f) (he : ∀ x, f x ∈ L ↔ T.cl x = 0) :
    T.H1 ≃ₗ[R] V ⧸ L :=
  quotientEquiv T.d.range L f surj he

def dualEquiv : (D).H1 ≃ₗ[A] Y :=
  actionEquiv D B₁ (H.inflate (ρ:=ρ) (χ:=χ) lc)
    (H.inflate_surjective (ρ:=ρ) (χ:=χ) lc) (H.inflate_boundary (ρ:=ρ) (χ:=χ) lc)

theorem dualEquiv_apply (η : (D).cycles) :
    H.dualEquiv (ρ:=ρ) (χ:=χ) lc ((D).cl η) =
      (B₁).mkQ (H.inflate (ρ:=ρ) (χ:=χ) lc η) := rfl

include H in
theorem finite_dual (hf : Finite (D).H1) : Finite Y :=
  Finite.of_equiv _ (H.dualEquiv (ρ:=ρ) (χ:=χ) lc).toEquiv

/- Any continuous finite quotient with the specified ramification
condition descends to the group unramified away from S. -/
include H in
theorem descend_hom {τ : G →* Γ} (hc : IsLocallyConstant τ) (ht : X.Supported S τ) :
    ∃ u : Q →* Γ, IsLocallyConstant u ∧ τ = u.comp π := by
  obtain ⟨f,hf,e⟩ := H.supported₁.mp
    ⟨hc,fun r hr g hg x => by rw [map_mul,ht r hr g hg,mul_one]⟩
  have e1 : f 1 = 1 := by simpa using (e 1).symm
  have em (a b : Q) : f (a*b) = f a * f b := by
    obtain ⟨x,rfl⟩ := H.quotient.surjective a
    obtain ⟨y,rfl⟩ := H.quotient.surjective b
    rw [← map_mul,← e,← e,← e,map_mul]
  exact ⟨⟨⟨f,e1⟩,em⟩,hf,DFunLike.ext _ _ e⟩

#print axioms dualEquiv
#print axioms finite_dual
#print axioms descend_hom
end NewProof.Temporary.PT.ByInertia
end
