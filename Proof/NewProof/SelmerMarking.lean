module

public import NewProof.SelmerTameKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Marking at a fresh unramified place

Frobenius agreement in a selected prolongation gives agreement on
the entire decomposition group, also for a separately recorded
determinant label.
-/
noncomputable section
namespace NewProof.Selmer.Presentation
open Topology
set_option maxHeartbeats 220000

variable {Γ H E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group E]
  {I : Subgroup H} {p q : ℕ} (B : Presentation I p q)
  (f : Γ →* E) (lc : IsLocallyConstant f) (loc : H →* Γ) (cont : Continuous loc)
  (inertia : ∀ x ∈ I, f (loc x) = 1)
  (g : Γ)

include lc cont inertia in
lemma compare (σ : H →* E) (hσ : IsLocallyConstant σ) (prime : B.P ≤ σ.ker)
    (matchF : f (g * loc B.φ * g⁻¹) = σ B.φ) (tame : σ B.τ = 1) (x : H) :
    f (g * loc x * g⁻¹) = σ x := by
  let k := (MulAut.conj g).toMonoidHom.comp loc
  have ck : Continuous k := ((continuous_const.mul cont).mul continuous_const)
  have unramified (z : H) (hz : z ∈ I) : (f.comp k) z = 1 := by
    change f (g * loc z * g⁻¹) = 1
    rw [map_mul,map_mul,map_inv,inertia z hz,mul_one,mul_inv_cancel]
  have e := B.tame.unique (f.comp k) σ (lc.comp_continuous ck) hσ
    (fun z hz => unramified z (B.le hz)) prime matchF ((unramified _ B.tau_mem).trans tame.symm)
  exact DFunLike.congr_fun e x

include lc cont inertia in
lemma label (matchF : f (g * loc B.φ * g⁻¹) = 1) (x : H) : f (g * loc x * g⁻¹) = 1 :=
  B.compare f lc loc cont inertia g 1 (IsLocallyConstant.const 1) (fun _ _ => rfl) matchF rfl x

#print axioms compare
#print axioms label
end NewProof.Selmer.Presentation
