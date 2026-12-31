module

public import NewProof.InertiaLocal
public import NewProof.InertiaExact

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Extract a homomorphism from the compact boundary, absorbing the
local coboundaries by conjugation and checking each exact inertia value. -/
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


def Corrects (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (c : G → G → M)
    (f : G → M) : Prop := ∀ g h, c g h = ρ (σ g) (f h) - f (g*h) + f g

variable {f : G → M} {t : L → B} {q : I → B}

theorem correction_mul (sec : SectionAt X π D S s) (act : Action π ι D σ ρ)
    (df : Corrects σ ρ (factor ι s) f) (g h : G) :
    ι.inc (-f (g*h)) * s (g*h) = ι.inc (-f g) * s g * (ι.inc (-f h) * s h) := by
  have e : -f (g*h) = -f g + ρ (σ g) (-f h) + factor ι s g h := by
    rw [df,map_neg]
    abel
  rw [e,ι.add,ι.add,act _ _ (sec.proj g),mul_assoc (_ * _) (ι.inc (factor ι s g h)),
    factor_eq _ sec]
  group

def correction (sec : SectionAt X π D S s) (act : Action π ι D σ ρ)
    (df : Corrects σ ρ (factor ι s) f) : G →* E where
  toFun g := ι.inc (-f g) * s g
  map_mul' := correction_mul sec act df
  map_one' := by
    have h := correction_mul sec act df 1 1
    rw [one_mul] at h
    exact mul_left_cancel ((mul_one _).trans h).symm

theorem local_conjugate (sec : SectionAt X π D S s) (act : Action π ι D σ ρ)
    (df : Corrects σ ρ (factor ι s) f) (d : LocalLift X π D r) (a : M)
    (db : ∀ g : X.decomp r, localDiff ι s d g = -f g - (ρ (σ g) a - a)) :
    ∃ k ∈ π.ker, ∀ g : X.decomp r, correction sec act df g = k * d.hom g * k⁻¹ := by
  refine ⟨ι.inc (-a),ι.mem _,?_⟩
  intro g
  have e : -f g = -a + localDiff ι s d g + ρ (σ g) a := by rw [db]; abel
  change ι.inc (-f g) * s g = _
  rw [e,ι.add,ι.add,act _ _ (sec.proj g),localDiff_eq ι sec,ι.neg]
  group

theorem local_prescribed (sec : SectionAt X π D S s) (act : Action π ι D σ ρ)
    (df : Corrects σ ρ (factor ι s) f) (d : LocalLift X π D r) (a : M)
    (sp : X.Split σ.ker r) (e : LocalHom X r M) (un : d.hom (atInertia X r) = 1)
    (db : ∀ g : X.decomp r, localDiff ι s d g + e.val g = -f g - (ρ (σ g) a - a)) :
    correction sec act df (X.τ r) = ι.inc (e.val (atInertia X r)) := by
  let g := atInertia X r
  have h := db g
  have sk : σ g = 1 := sp g.property
  simp [sk] at h
  change ι.inc (-f g) * s g = _
  rw [← h,add_comm,ι.add,localDiff_eq ι sec,show d.hom g = 1 from un,one_mul,inv_mul_cancel_right]

variable [DecidableEq P]
theorem extract_lift (sec : SectionAt X π D (places X t) s) (act : Action π ι D σ ρ)
    (d : ∀ j, LocalLift X π D (t j)) (e : ∀ i, LocalLift X π D (q i))
    (un : ∀ i, ∀ g : X.decomp (q i), (g : G) ∈ X.inertia (q i) → (e i).hom g = 1)
    (sp : ∀ i, X.Split σ.ker (q i)) (u : ∀ i, LocalHom X (q i) M)
    (exactness : Exact X σ ρ (Sum.elim t q) (factor ι s)
      (augment (fun j => localDiff ι s (d j)) (fun i => localDiff ι s (e i)) u)) :
    ∃ R : G →* E, IsLocallyConstant (R : G → E) ∧ X.Supported (places X t ∪ places X q) R ∧
      (∀ g, π (R g) = D g) ∧
      (∀ j, ∃ k ∈ π.ker, ∀ g : X.decomp (t j), R g = k * (d j).hom g * k⁻¹) ∧
      ∀ i, R (X.τ (q i)) = ι.inc ((u i).val (atInertia X (q i))) := by
  obtain ⟨w,a,lc,sup,df,db⟩ := exactness
  let R := correction sec act (f := w) df
  refine ⟨R,lc_pair lc sec.lc (fun v x => ι.inc (-v)*x),?_,?_,?_,?_⟩
  · intro b hb g hg
    have hn : X.prime b ∉ places X (Sum.elim t q) := by rw [union_places]; exact hb
    have h₁ := sup b hn g hg 1
    have h₂ := sec.sup b (fun h => hb (mem_union_left _ h)) g hg 1
    rw [one_mul] at h₁ h₂
    apply Eq.trans _ (map_one R)
    change ι.inc (-w g) * s g = ι.inc (-w 1) * s 1
    rw [h₁,h₂]
  · intro g
    change π (ι.inc _ * s g) = _
    rw [map_mul,unproject,one_mul,sec.proj]
  · intro j
    exact local_conjugate sec act df (d j) (a (.inl j)) (db (.inl j))
  · intro i
    exact local_prescribed sec act df (e i) (a (.inr i)) (sp i) (u i)
      (un i _ (X.τmem _)) (db (.inr i))

#print axioms extract_lift
end NewProof.Inertia
end
