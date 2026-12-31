module

public import NewProof.InertiaSection
public import NewProof.InertiaAugment

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A genuine local reference homomorphism supplies the local entry
of the compact cycle. The unramified reference needs no splitting
hypothesis on the group extension. -/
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


structure LocalLift (X : Sites G P B) (π : E →* J) (D : G →* J) (r : B) where
  hom : X.decomp r →* E
  lc : IsLocallyConstant (hom : X.decomp r → E)
  lift : ∀ g, π (hom g) = D g

def localDiff (ι : Kernel M π.ker) (s : G → E) (d : LocalLift X π D r)
    (x : X.decomp r) := readKernel ι (d.hom x * (s x)⁻¹)

theorem localDiff_eq (ι : Kernel M π.ker) (sec : SectionAt X π D S s)
    (d : LocalLift X π D r) (x : X.decomp r) :
    ι.inc (localDiff ι s d x) = d.hom x * (s x)⁻¹ := by
  apply read_eq
  change π _ = 1
  rw [map_mul,map_inv,d.lift,sec.proj,mul_inv_cancel]

theorem localDiff_error (act : Action π ι D σ ρ) (sec : SectionAt X π D S s)
    (d : LocalLift X π D r) :
    LocalError X σ ρ (factor ι s) r (localDiff ι s d) := by
  intro x y
  have reord (a b c d : M) (h : c + a + d = b) : a - b + c = -d := by
    rw [← h]
    abel
  apply reord
  apply ι.inj
  rw [ι.add,ι.add,act x _ (sec.proj x),localDiff_eq ι sec,localDiff_eq ι sec,
    localDiff_eq ι sec,eq_mul_inv_of_mul_eq (factor_eq ι sec x y),map_mul,Subgroup.coe_mul]
  group

theorem localDiff_lc (ι : Kernel M π.ker) (sec : SectionAt X π D S s)
    (d : LocalLift X π D r) : IsLocallyConstant (localDiff ι s d) :=
  lc_pair d.lc (sec.lc.comp_continuous continuous_subtype_val) (fun x y => readKernel ι (x*y⁻¹))

theorem localDiff_norm (ι : Kernel M π.ker) (sec : SectionAt X π D S s)
    (d : LocalLift X π D r) : localDiff ι s d 1 = 0 := by
  simp [localDiff,sec.norm,read_one]

variable {t : L → B} {q : I → B}

theorem actual_cone [IsTopologicalGroup G] [DecidableEq P] (act : Action π ι D σ ρ)
    (sec : SectionAt X π D (places X t) s) (old : ∀ j, LocalLift X π D (t j)) :
    Cone X σ ρ t (factor ι s) (fun j => localDiff ι s (old j)) :=
  ⟨factor_lc ι sec,factor_support ι sec,factor_two act sec,fun i => localDiff_lc ι sec (old i),
    fun i => localDiff_error act sec (old i),factor_normal _ sec,fun i => localDiff_norm ι sec (old i)⟩

/-- The unramified quotient is free profinite on its Frobenius. -/
structure UnramifiedFree (X : Sites G P B) (r : B) : Prop where
  realize : ∀ (H : Type) [Group H] [Finite H] (x : H), ∃ f : X.decomp r →* H,
    IsLocallyConstant (f : X.decomp r → H) ∧
    (∀ g : X.decomp r, (g : G) ∈ X.inertia r → f g = 1) ∧ f (atFrob X r) = x
  unique : ∀ (H : Type) [Group H] [Finite H] (f g : X.decomp r →* H),
    IsLocallyConstant (f : X.decomp r → H) → IsLocallyConstant (g : X.decomp r → H) →
    (∀ x : X.decomp r, (x : G) ∈ X.inertia r → f x = 1) → (∀ x : X.decomp r, (x : G) ∈ X.inertia r → g x = 1) →
    f (atFrob X r) = g (atFrob X r) → f = g

theorem free_lift [Finite J] [Finite E] (ponto : ∃ y, π y = D (X.φ r))
    (free : UnramifiedFree X r) (hd : IsLocallyConstant (D : G → J))
    (hu : ∀ g ∈ X.inertia r, D g = 1) :
    ∃ d : LocalLift X π D r, ∀ x : X.decomp r, (x : G) ∈ X.inertia r → d.hom x = 1 := by
  obtain ⟨y,hy⟩ := ponto
  obtain ⟨f,hf,un,he⟩ := free.realize E y
  have e := free.unique J (π.comp f) (D.comp (X.decomp r).subtype)
    (hf.comp π) (hd.comp_continuous continuous_subtype_val)
    (fun x hx => by rw [MonoidHom.comp_apply,un x hx,map_one]) (fun x hx => hu x hx)
    (by rw [MonoidHom.comp_apply,he,hy]; rfl)
  exact ⟨⟨f,hf,fun x => DFunLike.congr_fun e x⟩,un⟩

omit [Fintype I] in
theorem reference_lifts [Finite J] [Finite E]
    (hd : IsLocallyConstant (D : G → J)) (hu : X.Supported S D) (act : Action π ι D σ ρ)
    (sec : SectionAt X π D S s) (out : X.Avoids q S) (free : ∀ i, UnramifiedFree X (q i)) :
    ∃ d : ∀ i, LocalLift X π D (q i), (∀ i, ∀ x : X.decomp (q i), (x : G) ∈ X.inertia (q i) → (d i).hom x = 1) ∧
      References X σ ρ (factor ι s) q (fun i => localDiff ι s (d i)) := by
  choose d un using fun i => free_lift (π := π) ⟨s _,sec.proj _⟩ (free i) hd (hu _ (out i))
  refine ⟨d,un,fun i => localDiff_lc ι sec _,?_,fun i => localDiff_error act sec _,
    fun i => localDiff_norm ι sec _⟩
  intro i a ha x
  simp only [localDiff,map_mul,un i a ha,mul_one,Subgroup.coe_mul,sec.sup _ (out i) _ ha]

#print axioms actual_cone
#print axioms reference_lifts
end NewProof.Inertia
end
