module

public import NewProof.InertiaCone
public import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Normalized sections and factor sets for a finite abelian embedding
problem. No splitting of the finite extension is used. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

variable {π : E →* J} {s : G → E} {c : G → G → M} {r : B}
  {ι : Kernel M π.ker}


/-- The action in the extension over D factors through σ. -/
def Action (π : E →* J) (ι : Kernel M π.ker) (D : G →* J) (σ : G →* Γ)
    (ρ : Γ →* (M ≃ₗ[A] M)) : Prop :=
  ∀ g x, π x = D g → ∀ v, ι.inc (ρ (σ g) v) = x * ι.inc v * x⁻¹

structure SectionAt (X : Sites G P B) (π : E →* J) (D : G →* J) (S : Finset P)
    (s : G → E) : Prop where
  proj : ∀ g, π (s g) = D g
  norm : s 1 = 1
  lc : IsLocallyConstant s
  sup : Supported₁ X S s
  through : ∀ g h, D g = D h → s g = s h

theorem section_exists (hp : Function.Surjective π) (hd : IsLocallyConstant (D : G → J))
    (hu : X.Supported S D) : ∃ s, SectionAt X π D S s := by
  classical
  choose f hf using hp
  let u : J → E := fun x => if x = 1 then 1 else f x
  have h (x : J) : π (u x) = x := by
    by_cases e : x = 1
    · simp [u,e]
    · simp [u,e,hf]
  refine ⟨fun g => u (D g),fun g => h _,by simp [u],hd.comp u,?_,fun _ _ e => congrArg u e⟩
  intro r hr a ha g
  simp only [map_mul,hu r hr a ha,mul_one]

def readKernel (ι : Kernel M π.ker) (x : E) : M := by
  classical
  exact if h : x ∈ π.ker then (ι.onto _ h).choose else 0

theorem read_eq {x : E} (h : x ∈ π.ker) : ι.inc (readKernel ι x) = x := by
  rw [readKernel,dif_pos h]
  exact (ι.onto _ h).choose_spec

theorem unproject (ι : Kernel M π.ker) (v : M) : π (ι.inc v) = 1 := ι.mem v

theorem read_one : readKernel ι 1 = 0 :=
  ι.inj ((read_eq π.ker.one_mem).trans ι.zero.symm)

def factor (ι : Kernel M π.ker) (s : G → E) (g h : G) : M :=
  readKernel ι (s g * s h * (s (g*h))⁻¹)

theorem factor_eq (ι : Kernel M π.ker) (sec : SectionAt X π D S s) (g h : G) :
    ι.inc (factor ι s g h) * s (g*h) = s g * s h := by
  have mem : s g * s h * (s (g*h))⁻¹ ∈ π.ker := by
    change π _ = 1
    simp only [map_mul,map_inv,sec.proj,mul_inv_cancel]
  rw [factor,read_eq mem,inv_mul_cancel_right]

theorem factor_two (act : Action π ι D σ ρ) (sec : SectionAt X π D S s) :
    TwoCycle σ ρ (factor ι s) := by
  intro g h k
  have reorder (a b c d : M) (e : a + c = d + b) : a - b + c - d = 0 := by
    rw [show a - b + c - d = a + c - (d + b) by abel,e,sub_self]
  apply reorder
  apply ι.inj
  have eq (x y) : ι.inc (factor ι s x y) = s x * s y * (s (x*y))⁻¹ :=
    eq_mul_inv_of_mul_eq (factor_eq ι sec x y)
  simp only [ι.add,act g _ (sec.proj g),eq,mul_assoc]
  group

theorem factor_normal (ι : Kernel M π.ker) (sec : SectionAt X π D S s) (g : G) :
    factor ι s 1 g = 0 ∧ factor ι s g 1 = 0 := by
  simp [factor,sec.norm,read_one]


theorem factor_support (ι : Kernel M π.ker) (sec : SectionAt X π D S s) :
    Supported₂ X S (factor ι s) := by
  intro t ht a ha x y
  have hd : D a = 1 := by
    have h := sec.sup t ht a ha 1
    rw [one_mul,sec.norm] at h
    rw [← sec.proj,h,map_one]
  have he : s (x*a*y) = s (x*y) := sec.through _ _ (by simp [hd])
  have hf : s (x*(y*a)) = s (x*y) := sec.through _ _ (by simp [hd])
  simp only [factor,sec.sup t ht a ha,he,hf,and_self]

theorem factor_lc [IsTopologicalGroup G] (ι : Kernel M π.ker) (sec : SectionAt X π D S s) :
    IsLocallyConstant (Function.uncurry (factor ι s)) := by
  have h := lc_pair (sec.lc.comp_continuous (continuous_fst : Continuous (Prod.fst : G × G → G)))
    (sec.lc.comp_continuous continuous_snd) (· * ·)
  exact lc_pair h (sec.lc.comp_continuous continuous_mul) (fun x y => readKernel ι (x*y⁻¹))

#print axioms factor_two
#print axioms factor_support
end NewProof.Inertia
end
