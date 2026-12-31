module

public import NewProof.BlocksSelection
public import NewProof.InertiaLemma

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The obstruction equations for the binary specialization.
The lift rule u is fixed on J. Only the homomorphism into J varies.
No assumption of independence, or of surjectivity onto the whole
product, is made. -/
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

variable [DecidableEq P] [Fact p.Prime] {inv : Invariants X p} {t : L → B}
open NewProof.Blocks


structure Family (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (π : E →* J) (ι : Kernel M π.ker) (t : L → B) (I : Type) (d : ℕ) where
  joint : Finset I → G →* J
  rule : J → E
  old : ∀ a i, LocalLift X π (joint a) (t i)
  action : ∀ a, Action π ι (joint a) σ ρ
  lift : ∀ a, SectionAt X π (joint a) (places X t) (rule ∘ joint a)
  kernel : ∀ a, (joint a).ker ≤ σ.ker
  lc : ∀ a, IsLocallyConstant (joint a : G → J)
  support : ∀ a, X.Supported (places X t) (joint a)
  read : ∀ g, Read p d (fun a => joint a g)
  read_local : ∀ i, ∀ g : X.decomp (t i), Read p d (fun a => (old a i).hom g)
  constant : ∀ g h, rule (joint ∅ (g*h)) = rule (joint ∅ g) * rule (joint ∅ h)
  old_constant : ∀ i, ∀ g : X.decomp (t i), (old ∅ i).hom g = rule (joint ∅ g)

namespace Family
variable {d : ℕ} (F : Family X σ ρ π ι t I d)

def defect (a : Finset I) : Ambient X t M :=
  (factor ι (F.rule ∘ F.joint a),fun i => localDiff ι (F.rule ∘ F.joint a) (F.old a i))

omit [Fintype I] in
theorem at_origin : F.defect ∅ = 0 := by
  apply Prod.ext
  · ext g h
    change readKernel ι (F.rule _ * F.rule _ * (F.rule (F.joint ∅ (g*h)))⁻¹) = 0
    rw [F.constant,mul_inv_cancel,read_one]
  · funext i g
    change readKernel ι ((F.old ∅ i).hom g * (F.rule (F.joint ∅ g))⁻¹) = 0
    rw [F.old_constant,mul_inv_cancel,read_one]

omit [Fintype I] in
theorem global_degree [Finite J] (g h : G) : Low (d+d+d) (fun a => (F.defect a).1 g h) :=
  (((F.read g).pair (F.read h)).pair (F.read (g*h))).low
    (fun x => readKernel ι (F.rule x.1.1 * F.rule x.1.2 * (F.rule x.2)⁻¹))

omit [Fintype I] in
theorem local_degree [Finite E] [Finite J] (i : L) (g : X.decomp (t i)) :
    Low (d+d+d) (fun a => (F.defect a).2 i g) :=
  (((F.read_local i g).pair (F.read g)).low (p := p)
    (fun x => readKernel ι (x.1 * (F.rule x.2)⁻¹))).mono (by omega)

variable [IsTopologicalGroup G] [Finite J] [Finite E] [Finite M]
theorem select (T : CompactTrace X σ ρ χ inv t)
    (large : (d+d+d+d)*(p-1)*equationCount J M p < Fintype.card I) :
    ∃ a : Finset I, a.Nonempty ∧ ∀ η, Inflated (F.joint a) η.val →
      T.pair _ _ (actual_cone (F.action a) (F.lift a) (F.old a)) η = 0 := by
  obtain ⟨a,hn,ha⟩ := choose_blocks T (d+d+d) d F.defect F.joint
    (fun a => actual_cone (F.action a) (F.lift a) (F.old a)) F.at_origin
    F.global_degree F.local_degree F.read large
  refine ⟨a,hn,?_⟩
  rintro η ⟨u,hu⟩
  exact ha η ⟨fun j => u j.val,hu⟩

#print axioms select
end Family
end NewProof.Inertia
end
