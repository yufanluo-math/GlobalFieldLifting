module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalUnramified

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One may vary Frobenius by a centralizer matrix without changing
the given inertia homomorphism. For prescribed unramified powers α, β
of the old and new Frobenius matrices, the new representation is
g ↦ β(g) α(g)⁻¹ σ(g). We prove multiplicativity directly on G. -/
noncomputable section
namespace NewProof.Local.Unramified
open Matrix

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] {H : Subgroup G} {φ : G}

theorem left_induction (u : Unramified H φ) (P : G → Prop) (hc : IsClosed {g | P g})
    (h₀ : P 1) (hf : ∀ g, P g ↔ P (φ*g)) (hi : ∀ i ∈ H, ∀ g, P g ↔ P (i*g)) :
    ∀ g, P g := by
  let S : Subgroup G := {
    carrier := {x | ∀ g, P g ↔ P (x*g)}
    one_mem' := fun g => by rw [one_mul]
    mul_mem' := by
      intro x y hx hy g
      rw [mul_assoc]
      exact (hy g).trans (hx (y*g))
    inv_mem' := by
      intro x hx g
      have h := (hx (x⁻¹*g)).symm
      rwa [mul_inv_cancel_left] at h }
  have hle : Subgroup.closure (insert φ (H : Set G)) ≤ S := by
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|hg)
    · exact hf
    · exact hi g hg
  have hh : (Subgroup.closure (insert φ (H : Set G)) : Set G) ⊆ {g | P g} := by
    intro g hg
    have h : P (g*1) := ((hle hg) 1).mp h₀
    rwa [mul_one] at h
  have hh' := closure_minimal hh hc
  change ((Subgroup.closure (insert φ (H : Set G))).topologicalClosure : Set G) ⊆ _ at hh'
  rw [u.dense] at hh'
  exact fun g => hh' (Subgroup.mem_top g)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem multiplicative_left {f : G → E} {x : G} (hx : ∀ g, f (x*g) = f x * f g) (g : G) :
    (∀ y, f (g*y) = f g * f y) ↔ (∀ y, f (x*g*y) = f (x*g) * f y) := by
  simp only [mul_assoc,hx,mul_left_cancel_iff]

variable [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]

theorem hom_of_generators (u : Unramified H φ) (f : G → E) (hc : Continuous f)
    (h₀ : f 1 = 1) (hf : ∀ g, f (φ*g) = f φ * f g)
    (hi : ∀ i ∈ H, ∀ g, f (i*g) = f i * f g) :
    ∃ ρ : G →* E, (ρ : G → E) = f := by
  have h : IsClosed {g | ∀ y, f (g*y) = f g * f y} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (hc.comp (continuous_id.mul continuous_const))
      (hc.mul continuous_const)
  have hm := u.left_induction _ h (by intro y; rw [one_mul,h₀,one_mul])
    (multiplicative_left hf) (fun i he => multiplicative_left (hi i he))
  exact ⟨⟨⟨f,h₀⟩,hm⟩,rfl⟩

omit [IsTopologicalGroup E] in
theorem equal_on_generators (u : Unramified H φ) {ρ τ : G →* E} (hc : Continuous ρ)
    (hd : Continuous τ) (hf : ρ φ = τ φ) (hi : ∀ i ∈ H, ρ i = τ i) : ρ = τ := by
  apply MonoidHom.ext
  exact u.left_induction (fun g => ρ g = τ g) (isClosed_eq hc hd) (by rw [map_one,map_one])
    (fun g => by rw [map_mul,map_mul,hf,mul_left_cancel_iff])
    (fun i he g => by rw [map_mul,map_mul,hi i he,mul_left_cancel_iff])

variable [H.Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] in
theorem conjugate_central (σ : G →* E) {Z : E} (h : ∀ i ∈ H, Commute Z (σ i))
    (g : G) (i : G) (hi : i ∈ H) : Commute (σ g * Z * (σ g)⁻¹) (σ i) := by
  have hm : g⁻¹ * i * g ∈ H := by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (inferInstance : H.Normal) i hi g⁻¹
  have hh := (h _ hm).map (MulAut.conj (σ g)).toMonoidHom
  change Commute (σ g * Z * (σ g)⁻¹) (σ g * σ (g⁻¹ * i * g) * (σ g)⁻¹) at hh
  rwa [map_mul,map_mul,map_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at hh

theorem central_ratio (u : Unramified H φ) (σ α β : G →* E)
    (ca : Continuous α) (cb : Continuous β) (ha : H ≤ α.ker) (hb : H ≤ β.ker)
    (he : α φ = σ φ) {Y : E} (hf : β φ = Y * σ φ) (hy : ∀ i ∈ H, Commute Y (σ i)) :
    ∀ g, ∀ i ∈ H, Commute (β g * (α g)⁻¹) (σ i) := by
  let P := fun g => ∀ i ∈ H, Commute (β g * (α g)⁻¹) (σ i)
  have hc : IsClosed {g | P g} := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((cb.mul ca.inv).mul continuous_const) (continuous_const.mul (cb.mul ca.inv))
  apply u.left_induction P hc
  · intro i _
    simp
  · intro g
    unfold P
    have hprod : β (φ*g) * (α (φ*g))⁻¹ = Y * (σ φ * (β g * (α g)⁻¹) * (σ φ)⁻¹) := by
      rw [map_mul,map_mul,he,hf,_root_.mul_inv_rev]
      group
    rw [hprod]
    constructor
    · intro h i hi
      exact (hy i hi).mul_left (conjugate_central σ h φ i hi)
    · intro h
      have h' (i) (hi : i ∈ H) : Commute (σ φ * (β g * (α g)⁻¹) * (σ φ)⁻¹) (σ i) := by
        simpa only [inv_mul_cancel_left] using (hy i hi).inv_left.mul_left (h i hi)
      simpa only [map_inv,inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using
        conjugate_central σ h' φ⁻¹
  · intro i hi g
    unfold P
    rw [map_mul,map_mul,MonoidHom.mem_ker.mp (ha hi),MonoidHom.mem_ker.mp (hb hi),one_mul,one_mul]

theorem replace (u : Unramified H φ) (σ α β : G →* E)
    (cs : Continuous σ) (ca : Continuous α) (cb : Continuous β) (ha : H ≤ α.ker) (hb : H ≤ β.ker)
    (he : α φ = σ φ) {Y : E} (hf : β φ = Y * σ φ) (hy : ∀ i ∈ H, Commute Y (σ i)) :
    ∃ τ : G →* E, Continuous τ ∧ (∀ i ∈ H, τ i = σ i) ∧ τ φ = Y * σ φ := by
  let f := fun g => β g * (α g)⁻¹ * σ g
  have hc : Continuous f := (cb.mul ca.inv).mul cs
  have hm := u.central_ratio σ α β ca cb ha hb he hf hy
  have hi (i) (h : i ∈ H) : f i = σ i := by
    simp only [f,MonoidHom.mem_ker.mp (ha h),MonoidHom.mem_ker.mp (hb h),inv_one,one_mul]
  have hφ : f φ = Y * σ φ := by unfold f; rw [he,hf,inv_mul_cancel_right]
  have hmul (g : G) : f (φ*g) = f φ * f g := by
    rw [hφ]
    unfold f
    rw [map_mul,map_mul,map_mul,he,hf,_root_.mul_inv_rev]
    group
  obtain ⟨τ,hτ⟩ := u.hom_of_generators f hc (by simp [f]) hmul (by
    intro i h g
    rw [hi i h]
    unfold f
    rw [map_mul,map_mul,map_mul,MonoidHom.mem_ker.mp (ha h),MonoidHom.mem_ker.mp (hb h),
      one_mul,one_mul,← mul_assoc,(hm g i h).eq,mul_assoc])
  exact ⟨τ,by rw [hτ]; exact hc,fun i h => (congrFun hτ i).trans (hi i h),(congrFun hτ φ).trans hφ⟩

end NewProof.Local.Unramified
