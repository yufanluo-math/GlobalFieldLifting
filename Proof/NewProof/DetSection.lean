module

public import NewProof.DetExtension
public import NewProof.BlocksRemoval

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A uniform rule on the ambient finite product, and the fixed action
through the residual representation. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Moving
variable {T G Γ R : Type} [CommGroup T] [Group G] [Group Γ] [CommRing R]
open NewProof.Inertia NewProof.Blocks
variable {P B L : Type} [TopologicalSpace G] {X : Sites G P B}
  {σ : G →* Γ} {ρ : G →* GL ι k} {d : T →* (Alg D k (j+1))ˣ}
  {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j)}
  {a : Γ →* (M ≃ₗ[ZMod p] M)} {t : L → B}
local notation "U" => (fixed ι d)
local notation "J" => (GL ι (Alg D k j) × T)


omit [TopologicalSpace G] in
theorem action_on_fibre (ha : u.Acts σ a ((conGL D (j+1)).comp ρ))
    (hj : 1 ≤ j) {A : G →* J}
    (res : ∀ g, resGL hj (A g).1 = ρ g) :
    Action (stage ι d) (stage_kernel d u) A σ a := by
  intro g x e v
  have hid : redGL (Nat.le_succ j) (mat ι d x) = (A g).1 := congrArg Prod.fst e
  let C := conGL D (j+1) (ρ g)
  let F := mat ι d x
  have hf : F*C⁻¹ ∈ principal (aug D k (j+1)) 1 := by
    rw [principal_eq_ker (residue_ker (Nat.le_add_left 1 j)),MonoidHom.mem_ker]
    change resGL _ (F*C⁻¹) = 1
    rw [map_mul,map_inv,← red_res hj (Nat.le_succ j) F,hid,res]
    change ρ g * (resGL _ (conGL D (j+1) (ρ g)))⁻¹ = 1
    rw [res_con,mul_inv_cancel]
  have h := layers_commute (aug_zero D k (j+1)) (gamma_principal (u.mem (a (σ g) v))) hf
  have h' : u.inc (a (σ g) v) = C * u.inc v * C⁻¹ := ha g v
  rw [h'] at h
  apply fixed_ext
  · rw [map_mul,map_mul,map_inv]
    change u.inc (a (σ g) v) = F * u.inc v * F⁻¹
    rw [h']
    apply mul_right_cancel (b := F*C⁻¹)
    rw [h]
    simp [mul_assoc]
  · rw [map_mul,map_mul,map_inv]
    change (1:T) = _ * 1 * _
    rw [mul_one,mul_inv_cancel]

theorem rule_exists (d : T →* (Alg D k (j+1))ˣ) (i₀ : ι) (hj : 1 ≤ j) :
    ∃ f : J → fixed ι d, f 1 = 1 ∧
      (∀ x : J, GeneralLinearGroup.det x.1 = Units.map (reduce (Nat.le_succ j)).toMonoidHom
        (d x.2) → stage ι d (f x) = x) ∧
      ∀ (Z : GL ι k) b, GeneralLinearGroup.det (conGL D (j+1) Z) = d b →
        mat ι d (f (conGL D j Z,b)) = conGL D (j+1) Z ∧
        aux ι d (f (conGL D j Z,b)) = b := by
  classical
  obtain ⟨g,hg,hc⟩ := lift_rule (D := D) (k := k) i₀ hj (Nat.le_succ j)
  let ok (x : J) := GeneralLinearGroup.det x.1 =
    Units.map (reduce (Nat.le_succ j)).toMonoidHom (d x.2)
  let f (x : J) : fixed ι d :=
    if h : ok x then ⟨(g x.1 (d x.2),x.2),(hg x.1 (d x.2) h).2⟩ else 1
  have h (x : J) (hx : ok x) :
      mat ι d (f x) = g x.1 (d x.2) ∧ aux ι d (f x) = x.2 := by
    unfold f
    rw [dif_pos hx]
    exact ⟨rfl,rfl⟩
  have he (Z : GL ι k) b (e : GeneralLinearGroup.det (conGL D (j+1) Z) = d b) :
      mat ι d (f (conGL D j Z,b)) = conGL D (j+1) Z ∧ aux ι d (f (conGL D j Z,b)) = b := by
    have ho : ok (conGL D j Z,b) := by
      unfold ok
      dsimp only
      rw [← e]
      exact GeneralLinearGroup.map_det (reduce (Nat.le_succ j)) (conGL D (j+1) Z)
    obtain ⟨e₁,e₂⟩ := h _ ho
    exact ⟨e₁.trans (by dsimp only; rw [← e,hc]),e₂⟩
  refine ⟨f,?_,?_,he⟩
  · have e := he 1 1 (by rw [map_one,map_one,map_one])
    rw [map_one,map_one] at e
    exact fixed_ext e.1 e.2
  · intro x hx
    have hv := h x hx
    apply Prod.ext
    · change redGL _ (mat ι d (f x)) = x.1
      rw [hv.1,(hg _ _ hx).1]
    · exact hv.2

#print axioms action_on_fibre
#print axioms rule_exists
end NewProof.Trunc
end
