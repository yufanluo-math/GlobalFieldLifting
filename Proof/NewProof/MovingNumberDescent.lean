module

public import NewProof.MovingNumberCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Descent of the higher-exponent dual tests
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia Finset
set_option maxRecDepth 7700
set_option maxHeartbeats 280000
variable {G P B Γ I J : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  {S S' : Finset P} {r : B} [Fintype I] [Fintype J]
local notation "A" => ZMod m
local notation "U" => Row Γ A
variable {t : J → B} {T : I → B}
  (f : ∀ i, LocalHom X (T i) (Row Γ (ZMod m))) (a : LocalHom X r (Row Γ (ZMod m)))
  [DecidableEq P]
local notation "L" => listBranches t T r
local notation "Y" => (Test X σ χ (places X L))

omit [Fintype I] [Fintype J] [DecidableEq P] in
lemma tame_zero (ram : InertiaFacts X p S) (out : X.prime r ∉ S)
    (sr : X.Split σ.ker r) (η : Test X σ χ S') (h : η.val (X.τ r) = 0)
    (hm : ∃ k, m = p^k) :
    ∀ b, X.prime b = X.prime r → ∀ g ∈ X.inertia b, η.val g = 0 := by
  obtain ⟨k,hk⟩ := hm
  have hl : IsLocallyConstant (fun g => Multiplicative.ofAdd (η.val g)) :=
    η.property.1.comp Multiplicative.ofAdd
  have hom : ∀ a ∈ X.inertia r, ∀ b ∈ X.inertia r,
      Multiplicative.ofAdd (η.val (a*b)) = Multiplicative.ofAdd (η.val a) * Multiplicative.ofAdd (η.val b) :=
    fun a ha b _ => congrArg Multiplicative.ofAdd (right_kernel η (sr (X.ile r ha)) b)
  have exp : ∀ a ∈ X.inertia r, Multiplicative.ofAdd (η.val a) ^ (p^k) = 1 := by
    intro a _
    rw [← hk,← ofAdd_nsmul,← Nat.cast_smul_eq_nsmul A,ZMod.natCast_self,zero_smul]
    rfl
  have kill := ram.generator r out _ _ hl hom k exp (by rw [h]; rfl)
  intro v hv g hg
  obtain ⟨x,a,ha,rfl⟩ := ram.conj r v hv g hg
  exact vanish_conj η x a (sr (X.ile _ ha)) (Multiplicative.ofAdd.injective (kill _ ha))

def evaluation (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ) (S : Finset P) (r : B) :
    Test X σ χ S →ₗ[A] Covectors Γ A where
  toFun η := η.val (X.τ r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma descends (ram : InertiaFacts X p S) (out : X.prime r ∉ S)
    (sr : X.Split σ.ker r) (hm : ∃ k, m = p^k) (η : Y)
    (h : evaluation X σ χ (places X L) r η = 0) :
    ∃ ψ : DualTests X σ χ (places X t ∪ places X T), ψ.val = η.val := by
  refine ⟨⟨η.val,crossed η,?_⟩,rfl⟩
  intro b hb g hg
  by_cases he : X.prime b = X.prime r
  · exact tame_zero ram out sr η h hm b he g hg
  · exact η.property.2.2 b (by rw [list_places]; exact fun q => (mem_insert.mp q).elim he hb) g hg

#print axioms descends
end NewProof.Moving.Number
