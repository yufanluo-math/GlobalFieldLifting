module

public import NewProof.TemporaryCochains

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compactly supported cohomology in degree two

The cycles are normalized continuous pairs with the differential of
§2. The quotient uses exactly the image of the degree-one differential.
The local degree-zero terms act by the usual differential into degree
one, which is unchanged by Tate modification at real places.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  [Fintype L] [DecidableEq P] {t : L → B}
local notation "A" => ZMod m

def cycles₂ (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (t : L → B) :
    Submodule A ((G → G → M) × Locals X t M) where
  carrier := {w | Cone X σ ρ t w.1 w.2}
  zero_mem' := by
    change Cone X σ ρ t 0 0
    exact ⟨IsLocallyConstant.const _,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩,
      by intro g h k; simp,fun _ => IsLocallyConstant.const _,
      by intro i g h; simp,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  add_mem' := by
    rintro ⟨c,b⟩ ⟨d,a⟩ (z : Cone _ _ _ _ c b) (u : Cone _ _ _ _ d a)
    change Cone X σ ρ t (c+d) (b+a)
    refine ⟨lc_pair z.lc u.lc (· + ·),?_,?_,fun i => lc_pair (z.local_lc i)
      (u.local_lc i) (· + ·),?_,?_,?_⟩
    · intro r hr g hg x y
      simp only [Pi.add_apply,(z.support r hr g hg x y).1,(z.support r hr g hg x y).2,
        (u.support r hr g hg x y).1,(u.support r hr g hg x y).2,and_self]
    · intro x y v
      simp only [Pi.add_apply,map_add]
      rw [← sub_eq_zero.mp (z.dc x y v),← sub_eq_zero.mp (u.dc x y v)]
      abel
    · intro i g h
      simp only [Pi.add_apply,map_add,neg_add]
      rw [← z.db i g h,← u.db i g h]
      abel
    · intro g
      simp [z.normalized g,u.normalized g]
    · intro i
      simp [z.local_norm i,u.local_norm i]
  smul_mem' := by
    rintro a ⟨c,b⟩ (z : Cone _ _ _ _ c b)
    change Cone X σ ρ t (a • c) (a • b)
    refine ⟨z.lc.comp (a • ·),?_,?_,fun i => (z.local_lc i).comp (a • ·),?_,?_,?_⟩
    · intro r hr g hg x y
      simp only [Pi.smul_apply,(z.support r hr g hg x y).1,(z.support r hr g hg x y).2,and_self]
    · intro x y v
      simp only [Pi.smul_apply,map_smul,← smul_sub,← smul_add,z.dc x y v,smul_zero]
    · intro i g h
      simp only [Pi.smul_apply,map_smul,← smul_sub,← smul_add,z.db i g h,smul_neg]
    · intro g
      simp [z.normalized g]
    · intro i
      simp [z.local_norm i]

def boundaries₂ (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (t : L → B) :
    Submodule A (cycles₂ X σ ρ t) where
  carrier := {w | Exact X σ ρ t w.val.1 w.val.2}
  zero_mem' := by
    change Exact X σ ρ t 0 0
    exact ⟨0,0,IsLocallyConstant.const _,fun _ _ _ _ _ => rfl,
      by intro x y; simp,by intro i g; simp⟩
  add_mem' := by
    rintro z w ⟨f,a,hf,sf,df,ef⟩ ⟨g,b,hg,sg,dg,eg⟩
    refine ⟨f+g,a+b,lc_pair hf hg (· + ·),?_,?_,?_⟩
    · intro r hr x hx y
      simp only [Pi.add_apply,sf r hr x hx y,sg r hr x hx y]
    · intro x y
      change z.val.1 x y + w.val.1 x y = _
      simp only [df,dg,Pi.add_apply,map_add]
      abel
    · intro i x
      change z.val.2 i x + w.val.2 i x = _
      simp only [ef,eg,Pi.add_apply,map_add]
      abel
  smul_mem' := by
    rintro a z ⟨f,b,hf,sf,df,ef⟩
    refine ⟨a • f,a • b,hf.comp (a • ·),?_,?_,?_⟩
    · intro r hr x hx y
      simp only [Pi.smul_apply,sf r hr x hx y]
    · intro x y
      change a • z.val.1 x y = _
      simp only [df,Pi.smul_apply,map_smul,smul_add,smul_sub]
    · intro i x
      change a • z.val.2 i x = _
      simp only [ef,Pi.smul_apply,map_smul,smul_sub,smul_neg]

abbrev compactH2 (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (t : L → B) :=
  cycles₂ X σ ρ t ⧸ boundaries₂ X σ ρ t

theorem zero_iff (z : cycles₂ X σ ρ t) :
    (boundaries₂ X σ ρ t).mkQ z = 0 ↔ Exact X σ ρ t z.val.1 z.val.2 :=
  Submodule.Quotient.mk_eq_zero _

#print axioms zero_iff
end NewProof.Temporary.PT
end
