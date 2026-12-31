module

public import NewProof.BlocksTemporary
public import NewProof.MovingBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Eliminate every temporary prime after a successful specialization.
The commutator condition is quantified over current lifts. In particular
the correction may change after an earlier prime has been moved. -/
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

variable {R R₀ : G →* E}

omit [TopologicalSpace G] [DecidableEq P] [Fact p.Prime] in
theorem close_proj (h : Mixed.Close π.ker R₀ R) (g : G) : π (R g) = π (R₀ g) := by
  have e : π (R g * (R₀ g)⁻¹) = 1 := h g
  rwa [map_mul,map_inv,mul_inv_eq_one] at e

namespace Family
variable {d : ℕ} (F : Family X σ ρ π ι t I d)
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Finite J] [Finite E] [Finite M] [Fintype Γ]

theorem finish (ar : Inputs X σ ρ χ inv (places X t)) (dt : X.Distinct t)
    (atS : ArithmeticAt X σ χ p (places X t))
    (large : (d+d+d+d)*(p-1)*equationCount J M p < Fintype.card I)
    {W : Type} [Fintype W] (v : W → M) (span : Submodule.span A (Set.range v) = ⊤)
    (comm : ∀ a, a.Nonempty → ∀ U : G →* E, (∀ g, π (U g) = F.joint a g) →
      π.ker ≤ (⁅σ.ker,σ.ker⁆).map U)
    (avoid : Finset P) :
    ∃ (a : Finset I) (S' : Finset P) (U : G →* E), a.Nonempty ∧ places X t ⊆ S' ∧
      IsLocallyConstant (U : G → E) ∧ X.Supported S' U ∧ (∀ x, π (U x) = F.joint a x) ∧
      (∀ j, ∃ k ∈ π.ker, ∀ x : X.decomp (t j), U x = k * (F.old a j).hom x * k⁻¹) ∧
      ∀ x ∈ S', x ∉ places X t → x ∉ avoid ∧ ∃ r, X.prime r = x ∧
        X.Split σ.ker r ∧ U (X.φ r) = 1 ∧ ∃ j, U (X.τ r) = ι.inc (signed v j) := by
  obtain ⟨a,q,D,hn,hq,fresh,lc,supp,pr,old,new⟩ := F.temporary ar dt large v span avoid
  have act : ι.Acts σ ρ D := fun g => F.action a g _ (pr g)
  have hu (r : B) (out : X.prime r ∉ places X t) (g) (hg : g ∈ X.inertia r) :
      D g ∈ π.ker := (pr g).trans (F.support a r out _ hg)
  let ε : G →* Unit := 1
  have ec : IsLocallyConstant (ε : G → Unit) := IsLocallyConstant.const _
  have eu : X.Supported (places X t) ε := fun _ _ _ _ => rfl
  have move := moving_for_induction (Fact.out : p.Prime).two_le atS act hu ec eu
  let temp := fun (_ : B) (x y : E) => y ∈ π.ker ∧ ∃ j, x = ι.inc (signed v j)
  let goal := fun (_ : Unit) (x y : E) => y = 1 ∧ ∃ j, x = ι.inc (signed v j)
  have repair : Mixed.OneRepair X σ.ker π.ker (places X t) D temp
      (fun r => goal (ε (X.φ r))) := by
    apply Mixed.Moving.repair (goal := goal) move
    intro U hU r ht
    have eq (g) := (close_proj hU g).trans (pr g)
    obtain ⟨Δ,hΔ,e⟩ := comm a hn U eq (π.ker.inv_mem ht.1)
    obtain ⟨j,hj⟩ := ht.2
    refine ⟨hj.symm ▸ ι.mem _,Δ,hΔ,?_,j,hj⟩
    rw [map_mul,e,mul_inv_cancel]
  have ht (i) : X.Split σ.ker (q i) ∧ temp (q i) (D (X.τ (q i))) (D (X.φ (q i))) :=
    ⟨(new i).1,(new i).2.1,i,(new i).2.2⟩
  obtain ⟨S',U,inc,su,cu,cl,conj,rep⟩ := Mixed.remove_family repair avoid q hq
    (fun i h => fresh i (mem_union_left _ h)) supp lc ht
  refine ⟨a,S',U,hn,inc,cu,su,fun g => (close_proj cl g).trans (pr g),?_,?_⟩
  · intro j
    obtain ⟨k,hk,hk'⟩ := old j
    obtain ⟨l,hl,hl'⟩ := (conj (t j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).1
    refine ⟨l*k,π.ker.mul_mem hl hk,?_⟩
    intro x
    rw [hl' _ x.property,hk' x,mul_inv_rev]
    simp [mul_assoc]
  · intro x hx out
    obtain ⟨ha,r,eq,sp,done⟩ := rep x hx out
    exact ⟨fun e => ha (mem_union_left _ e),r,eq,sp,done⟩

#print axioms finish
end Family
end NewProof.Inertia
end
