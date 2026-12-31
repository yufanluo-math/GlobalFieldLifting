module

public import NewProof.TemporaryPairing
public import NewProof.MixedVariation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Varying the local terms on the compact cone

Inflated tests form a subspace of actual continuous cocycles. Neither a
choice of representatives in cohomology nor a perfect pairing on the
whole compact cone is needed for this linear algebra step.
-/
noncomputable section
namespace NewProof.Temporary
open Inertia Moving Finset
variable {G P B Γ L M J U : Type} [Group G] [TopologicalSpace G] [Group Γ]
  [Group J] [AddCommGroup U] {D : G →* J}
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {S : Finset P} [Fintype L] [DecidableEq P]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

def subtests (D : G →* J) (X : Sites G P B) (σ : G →* Γ)
    (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* (ZMod p)ˣ) (S : Finset P) :
    Submodule A (tests X σ ρ χ S) where
  carrier := {ψ | Inflated D ψ.val}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro ψ η ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun x => congrArg₂ (· + ·) (hf x) (hg x)⟩
  smul_mem' := by
    rintro a ψ ⟨f,hf⟩
    exact ⟨a • f,fun x => congrArg (a • ·) (hf x)⟩

variable {t : L → B} {c c' : G → G → M} {b b' : Locals X t M} {f : M → M}
    {inv : Invariants X p}

def variation (D : G →* J) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (inv : Invariants X p) (t : L → B) (z : U →+ Locals X t M) :
    U →+ (subtests D X σ ρ χ (places X t) →+ A) where
  toFun u :=
    { toFun ψ := ∑ i, inv (t i) (cup X σ ρ χ (t i) (z u i) ψ.val.val)
      map_zero' := by
        apply sum_eq_zero
        intro i _
        rw [← map_zero (inv (t i))]
        congr 1
        funext g h
        simp [cup,ev]
      map_add' := by
        intro ψ η
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← map_add]
        congr 1
        funext g h
        simp [cup,ev,mul_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro ψ
    change (∑ i, inv (t i) (cup X σ ρ χ (t i) (z 0 i) ψ.val.val)) = 0
    apply sum_eq_zero
    intro i _
    rw [map_zero, show cup X σ ρ χ (t i) ((0 : Locals X t M) i) ψ.val.val = 0 by
      funext g h; simp [cup,ev],map_zero]
  map_add' := by
    intro u v
    apply AddMonoidHom.ext
    intro ψ
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.add_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← map_add]
    congr 1
    funext g h
    simp [cup,ev,mul_add]

theorem change (tr : CompactTrace X σ ρ χ inv t)
    (z₀ : Cone X σ ρ t c b) (z₁ : Cone X σ ρ t c b')
    (z : U →+ Locals X t M) (u : U) (hb : ∀ i x, b' i x = z u i x + b i x)
    (ψ : subtests D X σ ρ χ (places X t)) :
    tr.pair c b' z₁ ψ.val = tr.pair c b z₀ ψ.val + variation D σ ρ χ inv t z u ψ := by
  obtain ⟨α,hα⟩ := tr.primitive _ _ z₀ ψ.val
  rw [tr.trace _ _ z₀ _ _ hα,tr.trace _ _ z₁ _ _ hα]
  unfold variation
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← map_add,add_assoc]
  congr 2
  funext g h
  simp only [Pi.add_apply,cup,ev,hb,map_add,mul_add,add_comm]

variable [Fact p.Prime] [IsTopologicalGroup G]

theorem simultaneous (tr : CompactTrace X σ ρ χ inv t)
    (hσ : IsLocallyConstant (σ : G → Γ)) (hs : X.Supported (places X t) σ)
    (hinv : ∀ i, KillsBoundaries X σ χ inv (t i))
    (z₀ : Cone X σ ρ t c b) (z₁ : Cone X σ ρ t c' b')
    (hc : ∀ g h, c' g h = f (c g h)) (hb : ∀ i g, b' i g = f (b i g))
    (comm : ∀ g v, ρ (σ g) (f v) = f (ρ (σ g) v))
    (z : U →+ Locals X t M)
    (detect : ∀ ψ : subtests D X σ ρ χ (places X t),
      (∀ u, variation D σ ρ χ inv t z u ψ = 0) → Killed σ ρ χ f ψ.val.val) :
    ∃ u, ∀ (b'' : Locals X t M), (∀ i x, b'' i x = z u i x + b' i x) →
      ∀ (z₂ : Cone X σ ρ t c' b'') ψ, Inflated D ψ.val → tr.pair c' b'' z₂ ψ = 0 := by
  let : Finite (tests X σ ρ χ (places X t)) := tr.finite
  let e := (tr.pair _ _ z₁).toAddMonoidHom.comp
    (subtests D X σ ρ χ (places X t)).subtype.toAddMonoidHom
  obtain ⟨u,hu⟩ := Mixed.cancel_functional (variation D σ ρ χ inv t z) e
    (fun ψ hψ => pair_zero tr hσ hs hinv z₀ z₁ hc hb comm ψ.val (detect ψ hψ))
  refine ⟨u,fun b'' h z₂ ψ hψ => ?_⟩
  exact (change tr z₁ z₂ z u h (D := D) ⟨ψ,hψ⟩).trans (hu ⟨ψ,hψ⟩)

#print axioms simultaneous
end NewProof.Temporary
end
