module

public import NewProof.InertiaLemma

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The regular module as a coefficient in compact duality

The tests in the compact trace are actual continuous crossed
homomorphisms. The same tests supply finite representatives for
the Frobenius choices.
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

def regular (Γ : Type) [Group Γ] (m : ℕ) : Γ →* (Row Γ (ZMod m) ≃ₗ[ZMod m] Row Γ (ZMod m)) where
  toFun g :=
    { __ := reg g
      invFun := reg g⁻¹
      left_inv x := by change reg g⁻¹ (reg g x) = x; rw [← reg_mul,inv_mul_cancel,reg_one]
      right_inv x := by change reg g (reg g⁻¹ x) = x; rw [← reg_mul,mul_inv_cancel,reg_one] }
  map_one' := LinearEquiv.ext (fun _ => reg_one _)
  map_mul' g h := LinearEquiv.ext (reg_mul g h)

abbrev Test (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ) (S : Finset P) :=
  tests X σ (regular Γ m) χ S

lemma crossed (η : Test X σ χ S) : DualCrossed σ χ η.val :=
  ⟨η.property.1,η.property.2.1⟩

def testOf (η : DualTests X σ χ S) : Test X σ χ S :=
  ⟨η.val,η.property.1.lc,η.property.1.add,η.property.2⟩

theorem finiteH1 (h : Finite (Test X σ χ S)) : FiniteH1 X σ χ S := by
  classical
  let := Finite.of_injective (testOf (X := X) (σ := σ) (χ := χ) (S := S))
    fun _ _ e => Subtype.ext (congrArg (fun η : Test X σ χ S => η.val) e)
  let := Fintype.ofFinite (DualTests X σ χ S)
  refine ⟨univ,fun ψ => ⟨ψ,mem_univ _,0,fun _ => ?_⟩⟩
  apply LinearMap.ext
  intro v
  simp [dualReg]

def Conjugate (X : Sites G P B) : Prop :=
  ∀ r t, X.prime t = X.prime r →
    ∃ x : G, ∀ g ∈ X.decomp t, ∃ h ∈ X.decomp r, g = x*h*x⁻¹

omit [TopologicalSpace G] in
lemma cover_list [DecidableEq P] (surj : Function.Surjective X.prime) (S : Finset P) :
    ∃ t : S → B, X.Distinct t ∧ places X t = S := by
  choose b hb using surj
  refine ⟨fun i => b i,fun i j e => Subtype.ext ?_,?_⟩
  · exact (hb i).symm.trans (e.trans (hb j))
  · ext v
    simp only [places,mem_image,mem_univ,true_and,Function.comp_apply,hb]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ i.property,fun hi => ⟨⟨v,hi⟩,rfl⟩⟩

lemma conjugate_cobound (dc : Conjugate X) {t : B} (he : X.prime t = X.prime r)
    {d : G → U} (hd : Crossed σ d)
    (h : ∃ a : U, ∀ g ∈ X.decomp r, d g = reg (σ g) a - a) :
    ∃ a : U, ∀ g ∈ X.decomp t, d g = reg (σ g) a - a := by
  obtain ⟨x,hx⟩ := dc r t he
  obtain ⟨a,ha⟩ := h
  refine ⟨reg (σ x) a - d x, fun g hg => ?_⟩
  obtain ⟨k,hk,eq⟩ := hx g hg
  have e : g*x = x*k := by rw [eq,inv_mul_cancel_right]
  have c := hd.add g x
  rw [e,hd.add,ha k hk,map_sub] at c
  rw [map_sub,← reg_mul,← map_mul,e,map_mul,reg_mul]
  rw [← sub_eq_iff_eq_add.mpr c]
  abel

#print axioms finiteH1
#print axioms conjugate_cobound
end NewProof.Moving.Number
