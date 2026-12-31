module

public import NewProof.DetSection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Input for the step on the number of variables. The local
homomorphisms can be chosen separately above every specialization.
No lift or obstruction vanishing is assumed over the global group. -/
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
variable [Fintype I] [Fintype L] [DecidableEq P] {bnd : ℕ} {hj : 1 ≤ j}


structure Batch (X : Sites G P B) (σ : G →* Γ) (ρ : G →* GL ι k)
    (d : T →* (Alg D k (j+1))ˣ) (t : L → B) (I : Type) (p bnd : ℕ) (hj : 1 ≤ j) where
  joint : Finset I → G →* J
  target : ∀ _s i, X.decomp (t i) →* fixed ι d
  continuous : ∀ s, IsLocallyConstant (joint s : G → J)
  supported : ∀ s, X.Supported (places X t) (joint s)
  coord : ∀ s, (joint s).ker ≤ σ.ker
  residual : ∀ s g, resGL hj (joint s g).1 = ρ g
  det : ∀ s g, GeneralLinearGroup.det (joint s g).1 =
    Units.map (reduce (Nat.le_succ j)).toMonoidHom (d (joint s g).2)
  lift : ∀ s i (x : X.decomp (t i)), stage ι d (target s i x) = joint s x
  lc : ∀ s i, IsLocallyConstant (target s i : X.decomp (t i) → fixed ι d)
  degree : ∀ g, Read p bnd (fun s => joint s g)
  degree_local : ∀ i (x : X.decomp (t i)), Read p bnd (fun s => target s i x)
  origin : ∀ g, (joint ∅ g).1 = conGL D j (ρ g)
  origin_det : ∀ g, GeneralLinearGroup.det (conGL D (j+1) (ρ g)) = d (joint ∅ g).2
  origin_local : ∀ i (x : X.decomp (t i)), mat ι d (target ∅ i x) = conGL D (j+1) (ρ x)

namespace Batch
variable [Fact p.Prime] (A : Batch X σ ρ d t I p bnd hj)

omit [Fintype I] in
theorem realize (i₀ : ι) (ha : u.Acts σ a ((conGL D (j+1)).comp ρ)) :
    ∃ F : Family X σ a (stage ι d) (stage_kernel d u) t I bnd,
      F.joint = A.joint ∧ ∀ s i, (F.old s i).hom = A.target s i := by
  obtain ⟨f,h1,hs,hc⟩ := rule_exists d i₀ hj
  have ho (g : G) : mat ι d (f (A.joint ∅ g)) = conGL D (j+1) (ρ g) ∧
      aux ι d (f (A.joint ∅ g)) = (A.joint ∅ g).2 := by
    have h := hc (ρ g) _ (A.origin_det g)
    rw [← A.origin,Prod.mk.eta] at h
    exact h
  let old (s : Finset I) (i : L) : LocalLift X (stage ι d) (A.joint s) (t i) :=
    ⟨A.target s i,A.lc s i,A.lift s i⟩
  have hl (s) : SectionAt X (stage ι d) (A.joint s) (places X t) (f ∘ A.joint s) := by
    refine ⟨fun g => hs _ (A.det s g),?_,(A.continuous s).comp f,?_,fun _ _ e => congrArg f e⟩
    · rw [Function.comp_apply,map_one,h1]
    · intro r hr z hz g
      simp only [Function.comp_apply,map_mul,A.supported s r hr z hz,mul_one]
  have hmul (g h : G) : f (A.joint ∅ (g*h)) = f (A.joint ∅ g) * f (A.joint ∅ h) := by
    apply fixed_ext
    · rw [(ho _).1,map_mul,map_mul,map_mul,(ho _).1,(ho _).1]
    · rw [(ho _).2,map_mul,map_mul,(ho _).2,(ho _).2,Prod.snd_mul]
  have hol (i) (x : X.decomp (t i)) : (old ∅ i).hom x = f (A.joint ∅ x) :=
    fixed_ext ((A.origin_local i x).trans (ho x).1.symm)
      ((congrArg Prod.snd (A.lift ∅ i x)).trans (ho x).2.symm)
  exact ⟨⟨A.joint,f,old,fun s => action_on_fibre ha hj (A.residual s),hl,
    A.coord,A.continuous,A.supported,A.degree,A.degree_local,hmul,hol⟩,rfl,fun _ _ => rfl⟩

#print axioms realize
end Batch
end NewProof.Trunc
end
