module

public import NewProof.TemporaryThird
public import NewProof.TemporaryDescent

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Exactness of degree-three localization on supported cochains
follows from injectivity of localization on the actual H³ quotient. -/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia
variable {G P B L Q : Type} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
  {X : Sites G P B} {m : ℕ} [Fintype L] [DecidableEq P] {t : L → B}
  {π : G →* Q} {ε : Q →* (ZMod m)ˣ} (H : ByInertia X (places X t) π)
local notation "A" => ZMod m

def localization₃ (X : Sites G P B) (t : L → B) (π : G →* Q)
    (hπ : Continuous π) (ε : Q →* Aˣ) :
    scalarH3 ε →ₗ[A] ∀ i, scalarH3 (ε.comp (π.comp (X.decomp (t i)).subtype)) :=
  LinearMap.pi (fun i => restrictH3 ε (π.comp (X.decomp (t i)).subtype)
    (hπ.comp continuous_subtype_val))

theorem ByInertia.third_injection
    (inj : Function.Injective (localization₃ X t π H.quotient.continuous ε)) :
    ThirdInjection X (ε.comp π) t := by
  intro c lc hs dc loc
  obtain ⟨d,hd,eq⟩ := H.supported₃.mp ⟨lc,hs⟩
  have dd : Closed₃ ε d := by
    intro x y z w
    obtain ⟨a,rfl⟩ := H.quotient.surjective x
    obtain ⟨b,rfl⟩ := H.quotient.surjective y
    obtain ⟨e,rfl⟩ := H.quotient.surjective z
    obtain ⟨f,rfl⟩ := H.quotient.surjective w
    simpa only [eq,map_mul,MonoidHom.comp_apply] using dc a b e f
  let D : scalarCycles₃ ε := ⟨d,hd,dd⟩
  have ez : (scalarBoundaries₃ ε).mkQ D = 0 := by
    apply inj
    rw [map_zero]
    funext i
    let j := π.comp (X.decomp (t i)).subtype
    let cj : Continuous j := H.quotient.continuous.comp continuous_subtype_val
    change (scalarBoundaries₃ (ε.comp j)).mkQ (restrictCycles₃ ε j cj D) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨b,hb,eb⟩ := loc i
    refine ⟨-b,hb.comp Neg.neg,?_⟩
    intro x y z
    change (ε (π x)).val * (-b y z) - -b (x*y) z + -b x (y*z) - -b x y = d (π x) (π y) (π z)
    rw [← eq,mul_neg,← neg_neg (c x y z),← eb x y z,MonoidHom.comp_apply]
    abel
  obtain ⟨a,ha,ea⟩ := (Submodule.Quotient.mk_eq_zero _).mp ez
  have hx := H.supported₂.mpr
    (show ∃ u : Q → Q → A, IsLocallyConstant (Function.uncurry u) ∧ ∀ x y : G,
      a (π x) (π y) = u (π x) (π y) from ⟨a,ha,fun _ _ => rfl⟩)
  refine ⟨fun x y => a (π x) (π y),hx.1,hx.2,?_⟩
  intro x y z
  simp only [map_mul,MonoidHom.comp_apply,eq]
  exact ea (π x) (π y) (π z)

#print axioms ByInertia.third_injection
end NewProof.Temporary.PT
end
