module

public import NewProof.LocalInertiaCenter

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Simultaneous integral conjugation of the fixed-inertia family.
Every member carries a saturated direction lattice. Equality after
reduction holds with the same reference lattice through every width. -/
noncomputable section
namespace NewProof.Local.Inertia
open Matrix LiftingAudit AuxTame NewProof.Local.Frame

variable {R ι G : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Group G] {H : Subgroup G} {φ : G} {σ₀ σ τ : G →* GL ι R}
  {π q : R} {w t e a r : ℕ}

theorem rep_product (U V : GL ι R) (σ : G →* GL ι R) :
    representation (U*V) σ = representation U (representation V σ) := by
  apply MonoidHom.ext
  intro g
  change U*V * σ g * (U*V)⁻¹ = U * (V * σ g * V⁻¹) * U⁻¹
  rw [_root_.mul_inv_rev]
  simp only [mul_assoc]

theorem correct_conjugate {β : Type} {z : Cochain β ι R} {g : β → G}
    (U : GL ι R) (h : CorrectsOn π a r g z σ τ) :
    CorrectsOn π a r g (cochains U z) (representation U σ) (representation U τ) := by
  intro i
  rw [val_apply,val_inv,← act_mul,act_map,h i,← act_map,map_add,act_one,map_smul]
  rfl

variable [TopologicalSpace R] [TopologicalSpace G]

structure Model (π : R) (w t : ℕ) (H : Subgroup G) (φ : G) (σ₀ : G →* GL ι R) where
  core : G →* GL ι R
  base : Base π w t H φ σ₀ core
  frame : GL ι R
  small : red π w frame = 1

namespace Model
variable (m : Model π w t H φ σ₀)

def rep := representation m.frame m.core

def directions := (allowed π (restriction H σ₀) (m.core φ)).map (cochains m.frame).toLinearMap

def all (π : R) (w t : ℕ) (H : Subgroup G) (φ : G) (σ₀ : G →* GL ι R) :=
  Set.range (rep : Model π w t H φ σ₀ → G →* GL ι R)

theorem center (hs : Continuous σ₀) : σ₀ ∈ all π w t H φ σ₀ := by
  refine ⟨⟨σ₀,⟨hs,fun _ => rfl,rfl,rfl⟩,1,map_one _⟩,?_⟩
  ext g : 1
  change 1 * σ₀ g * 1⁻¹ = σ₀ g
  simp

theorem cont [IsTopologicalRing R] : Continuous m.rep :=
  (continuous_const.mul m.base.cont).mul continuous_const

theorem det (g : G) : GeneralLinearGroup.det (m.rep g) = GeneralLinearGroup.det (σ₀ g) := by
  change GeneralLinearGroup.det (m.frame * m.core g * m.frame⁻¹) = _
  rw [map_mul,map_mul,map_inv,mul_comm (GeneralLinearGroup.det m.frame),mul_assoc,
    mul_inv_cancel,mul_one,m.base.det]

theorem congr (i : Option H) :
    red π w (m.rep (gen H φ i)) = red π w (σ₀ (gen H φ i)) := by
  let g := gen H φ i
  change red π w (m.frame * m.core g * m.frame⁻¹) = _
  rw [map_mul,map_mul,map_inv,m.small,one_mul,inv_one,mul_one]
  cases i with
  | none => exact red_weaken (Nat.le_add_left _ _) m.base.frob
  | some i => exact congrArg (red π w) (congrFun m.base.inert i)

theorem saturated [IsDomain R] (z : Cochain (Option H) ι R)
    (hz : π • z ∈ m.directions) : z ∈ m.directions := by
  obtain ⟨v,rfl⟩ := (cochains m.frame).surjective z
  obtain ⟨y,hy,he⟩ := hz
  have hv : y = π • v := (cochains m.frame).injective (he.trans (map_smul _ _ _).symm)
  exact ⟨_,sat_of_smul (hv ▸ hy),rfl⟩

theorem cobound (B : Matrix ι ι R) : matrixCobound m.rep B ∘ gen H φ ∈ m.directions := by
  obtain ⟨C,rfl⟩ := (act m.frame).surjective B
  refine ⟨matrixCobound m.core C ∘ gen H φ,le_sat (mem_raw.mpr ⟨C,?_,?_⟩),?_⟩
  · intro i
    rw [← m.base.inert]
    rfl
  · change delta (m.core φ) C - delta (m.core φ) C ∈ _
    rw [sub_self]
    exact (traceless _).zero_mem
  · exact funext fun i => congrFun (Frame.cobound m.frame m.core C) (gen H φ i)

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem finite (hp : π ≠ 0) : Module.Finite R m.directions := by
  have := finite_allowed hp (restriction H σ₀) (m.core φ)
  exact Module.Finite.equiv (Submodule.equivMapOfInjective _ (cochains m.frame).injective _)

variable [H.Normal]

theorem dim [CharZero R] [Nonempty ι] (hp : π ≠ 0) :
    Module.finrank R m.directions = Fintype.card ι ^ 2 - 1 :=
  ((cochains m.frame).submoduleMap _).finrank_eq.symm.trans (allowed_rank hp m.base.normalizes)

omit [IsDiscreteValuationRing R] in
theorem constant (hp : π ≠ 0) (ht : Clears π (boundary (restriction H σ₀)).range t)
    (hr : r ≤ w) :
    modCochain π r '' (m.directions : Set (Cochain (Option H) ι R)) =
      modCochain π r '' (allowed π (restriction H σ₀) (σ₀ φ) : Set (Cochain (Option H) ι R)) := by
  have hid : (cochains (G := Option H) (1 : GL ι (PrincipalAdicQuotient π r)) : _ → _) = id := by
    funext z i
    change (1 : GL ι _).val * z i * (1 : GL ι _)⁻¹.val = z i
    rw [inv_one,Units.val_one,one_mul,mul_one]
  unfold directions
  rw [Frame.image,show GeneralLinearGroup.map (principalAdicMk π r) m.frame = 1 from
    red_one_weaken hr m.small,hid,Set.image_id]
  exact Inertia.constant hp ht m.base.normalizes (Inertia.normalizes _ _) m.base.frob hr

variable [IsTopologicalGroup G] [IsTopologicalRing R] [T2Space R]
  [IsAdicComplete (principalAdicIdeal π) R] [∀ n, Finite (PrincipalAdicQuotient π n)]

theorem step (u : Unramified H φ) (hp : Irreducible π) (hi : IsAdic (principalAdicIdeal π))
    (ht : Clears π (boundary (restriction H σ₀)).range t)
    (hq : (Fintype.card ι:R)*q = π^e) (ha : cost w t e ≤ a) (hr : cost r t e ≤ a)
    {z : Cochain (Option H) ι R} (hz : z ∈ m.directions) :
    ∃ τ ∈ all π w t H φ σ₀, CorrectsOn π a r (gen H φ) z m.rep τ := by
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨τ,bt,P,hP,hc⟩ := m.base.step u hp hi ht hq ha hr hv
  have hd : red π w (m.frame * P) = 1 := by rw [map_mul,m.small,hP,one_mul]
  let m' : Model π w t H φ σ₀ := ⟨τ,bt,m.frame * P,hd⟩
  refine ⟨m'.rep,⟨m',rfl⟩,?_⟩
  have he : m'.rep = representation m.frame (representation P τ) := rep_product _ _ _
  rw [he]
  exact correct_conjugate _ hc

end Model
end NewProof.Local.Inertia
