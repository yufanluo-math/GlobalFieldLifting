module

public import NewProof.InertiaPairs
public import NewProof.InertiaCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Dual classes orthogonal to an unramified increment at each new
prime descend to the old support. We prove this on actual cocycles,
including every conjugate inertia group. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => M →ₗ[A] A

local notation "Y" => (tests X σ ρ χ S)

variable {T : Finset P} {t : L → B} {q : I → B}

theorem vanish_conj (η : Y) (x a : G) (ha : σ a = 1) (zero : η.val a = 0) :
    η.val (x*a*x⁻¹) = 0 := by
  have e : η.val (x*a) = η.val x := by
    ext v
    rw [η.property.2.1,zero,LinearMap.zero_apply,mul_zero,add_zero]
  apply LinearMap.ext
  intro v
  have z := η.property.2.1 x x⁻¹ v
  rw [mul_inv_cancel,(on_kernel η).one,LinearMap.zero_apply] at z
  rw [η.property.2.1,e,map_mul,ha,mul_one,← z,LinearMap.zero_apply]

theorem tame_test (ram : InertiaFacts X p S) {r : B} (out : X.prime r ∉ S)
    (sp : X.Split σ.ker r) (η : tests X σ ρ χ T) (zero : η.val (X.τ r) = 0) :
    ∀ t, X.prime t = X.prime r → ∀ g ∈ X.inertia t, η.val g = 0 := by
  have hl : IsLocallyConstant (fun g => Multiplicative.ofAdd (η.val g)) :=
    η.property.1.comp Multiplicative.ofAdd
  have hom : ∀ a ∈ X.inertia r, ∀ b ∈ X.inertia r,
      Multiplicative.ofAdd (η.val (a*b)) = Multiplicative.ofAdd (η.val a) * Multiplicative.ofAdd (η.val b) :=
    fun a ha b _ => congrArg Multiplicative.ofAdd (right_kernel η (sp (X.ile r ha)) b)
  have exp : ∀ a ∈ X.inertia r, Multiplicative.ofAdd (η.val a) ^ (p^1) = 1 := by
    intro a _
    rw [pow_one,← ofAdd_nsmul,← Nat.cast_smul_eq_nsmul A,ZMod.natCast_self,zero_smul]
    rfl
  have kill := ram.generator r out _ _ hl hom 1 exp (by rw [zero]; rfl)
  intro v hv g hg
  obtain ⟨x,a,ha,rfl⟩ := ram.conj r v hv g hg
  exact vanish_conj η x a (sp (X.ile _ ha)) (Multiplicative.ofAdd.injective (kill _ ha))

variable [DecidableEq P]

omit [TopologicalSpace G] in
theorem union_places (X : Sites G P B) (t : L → B) (q : I → B) :
    places X (Sum.elim t q) = places X t ∪ places X q := by
  ext a
  simp only [places,mem_image,mem_univ,true_and,Function.comp_apply,mem_union]
  constructor
  · rintro ⟨i|j,h⟩
    · exact .inl ⟨i,h⟩
    · exact .inr ⟨j,h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

theorem tests_descent (ram : InertiaFacts X p (places X t)) (out : X.Avoids q (places X t))
    (sp : ∀ i, X.Split σ.ker (q i)) (η : tests X σ ρ χ (places X (Sum.elim t q)))
    (zero : ∀ i, η.val (X.τ (q i)) = 0) :
    ∃ ξ : tests X σ ρ χ (places X t), ξ.val = η.val := by
  refine ⟨⟨η.val,η.property.1,η.property.2.1,?_⟩,rfl⟩
  intro r hr
  by_cases h : X.prime r ∈ places X q
  · obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact tame_test ram (out i) (sp i) η (zero i) r eq.symm
  · apply η.property.2.2
    rw [union_places]
    exact fun u => (mem_union.mp u).elim hr h

#print axioms tests_descent
end NewProof.Inertia
end
