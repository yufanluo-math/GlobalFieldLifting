module

public import GlobalProof.Prolong
public import GroundTheory.ProfiniteCohomology.RestrictedRamification.LocalMaps

@[expose] public section


/-!
# A compatible embedding for each prolongation

Pull back the norm ring along any embedding in the local algebraic
closure, then conjugate the embedding so the pullback is the specified
valuation ring. The local Galois action restricts continuously to the
stabilizer of that ring.
-/
noncomputable section
namespace GlobalProof.FF.LocalClosure
open GroundTheory.ProfCoh
open scoped Pointwise
variable {K : Type} [Field K] {L : Type} [NormedField L]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

def normRing (h : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) : ValuationSubring L where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (h x y).trans (max_le hx hy)
  neg_mem' {x} hx := by change ‖-x‖ ≤ 1; rw [norm_neg]; exact hx
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀

variable [Algebra K L]

theorem choose_embedding [IsAlgClosed L] (a : Point K)
    (h : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hc : ∀ x : K, x ∈ a.v.val ↔ ‖algebraMap K L x‖ ≤ 1) :
    ∃ B : Ω →ₐ[K] L, ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1 := by
  let i : Ω →ₐ[K] L := IsAlgClosed.lift
  let u := (normRing h).comap i.toRingHom
  have hu : u.comap (algebraMap K Ω) = a.v.val := by
    apply ValuationSubring.ext
    intro x
    change ‖i (algebraMap K Ω x)‖ ≤ 1 ↔ _
    rw [i.commutes,hc]
  let b : Point K := ⟨a.v,u,hu⟩
  obtain ⟨g,hg⟩ := transitive K a b rfl
  refine ⟨i.comp g.toAlgHom,fun x => ?_⟩
  change x ∈ a.w ↔ g x ∈ b.w
  rw [← hg,ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change x ∈ a.w ↔ g.symm (g x) ∈ a.w
  rw [g.symm_apply_apply]

variable {F : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

def restrictToDecomposition (a : Point K) (B : Ω →ₐ[K] L)
    (hB : ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1)
    (hisom : ∀ (g : Gal(L/F)) (z : L), ‖g z‖ = ‖z‖) :
    Gal(L/F) →* D a :=
  (decompHom F B).codRestrict (D a) (by
    intro g
    apply MulAction.mem_stabilizer_iff.mpr
    apply ValuationSubring.ext
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,← map_inv]
    change decompHom F B g⁻¹ x ∈ a.w ↔ _
    rw [hB,hB,decompHom_apply,hisom])

theorem restrict_continuous (a : Point K) (B : Ω →ₐ[K] L)
    (hB : ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1)
    (hisom : ∀ (g : Gal(L/F)) (z : L), ‖g z‖ = ‖z‖) :
    Continuous (restrictToDecomposition a B hB hisom) :=
  (continuous_decompHom B).subtype_mk _

theorem restrict_apply (a : Point K) (B : Ω →ₐ[K] L)
    (hB : ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1)
    (hisom : ∀ (g : Gal(L/F)) (z : L), ‖g z‖ = ‖z‖)
    (g : Gal(L/F)) (x : Ω) :
    B ((restrictToDecomposition a B hB hisom g).val x) = g (B x) :=
  decompHom_apply B g x

theorem stable (a : Point K) (B : Ω →ₐ[K] L)
    (hB : ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1) (d : D a) (x : Ω) :
    ‖B (d.val x)‖ ≤ 1 ↔ ‖B x‖ ≤ 1 := by
  have h : d.val • a.w = a.w := d.property
  rw [← hB,← hB]
  have e : d.val x ∈ d.val • a.w ↔ x ∈ a.w := by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change d.val.symm (d.val x) ∈ a.w ↔ _
    rw [d.val.symm_apply_apply]
  rwa [h] at e

#print axioms choose_embedding
#print axioms restrict_continuous
#print axioms restrict_apply
#print axioms stable
end GlobalProof.FF.LocalClosure
end
