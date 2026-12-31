module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import NewProof.LocalFrobAction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A continuous change of the integral Frobenius with precisely the
original inertia and determinant. -/
noncomputable section
namespace NewProof.Local.Unramified
open Matrix Selmer Graded

variable {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [Fintype ι] [DecidableEq ι] [TopologicalSpace R] {H : Subgroup G} {φ : G}
  {I : Ideal R} [IsAdicComplete I R] [∀ m, Finite (trunc I m)]

theorem powers (u : Unramified H φ) (hi : IsAdic I) (X : GL ι R) :
    ∃ ρ : G →* GL ι R, Continuous ρ ∧ H ≤ ρ.ker ∧ ρ φ = X := by
  let redM := fun m => GeneralLinearGroup.map (n := ι) (proj I m)
  choose ρ hρ using fun m => u.finite (redM m X)
  have hcomp {m n} (h : m ≤ n) (g) :
      GeneralLinearGroup.map (Ideal.Quotient.factorPow I h) (ρ n g) = ρ m g := by
    let f := GeneralLinearGroup.map (n := ι) (Ideal.Quotient.factorPow I h)
    have he : f.comp (ρ n) = ρ m := by
      apply u.unique _ _ ((hρ n).1.comp f) (hρ m).1 _ (hρ m).2.1
      · rw [MonoidHom.comp_apply,(hρ n).2.2,(hρ m).2.2]; rfl
      · intro x hx
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ n).2.1 hx),map_one]
    exact DFunLike.congr_fun he g
  let P := adicRepresentation I ρ hcomp
  have hs (m g) : redM m (P g) = ρ m g := adicRepresentation_reduce I ρ hcomp g m
  refine ⟨P,adicRepresentation_continuous I ρ hcomp hi (fun m => (hρ m).1),?_,
    Mixed.unit_ext I (fun m => (hs m φ).trans (hρ m).2.2)⟩
  intro g hg
  apply Mixed.unit_ext I
  intro m
  exact (hs m g).trans ((MonoidHom.mem_ker.mp ((hρ m).2.1 hg)).trans (map_one _).symm)

variable [H.Normal] [IsTopologicalRing R] [T2Space R]

theorem frobenius_change (u : Unramified H φ) (hi : IsAdic I)
    {σ : G →* GL ι R} (hs : Continuous σ) {Y : GL ι R}
    (hd : GeneralLinearGroup.det Y = 1) (hc : ∀ i ∈ H, Commute Y (σ i)) :
    ∃ τ : G →* GL ι R, Continuous τ ∧
      (∀ g, GeneralLinearGroup.det (τ g) = GeneralLinearGroup.det (σ g)) ∧
      (∀ i ∈ H, τ i = σ i) ∧ τ φ = Y * σ φ := by
  obtain ⟨α,ca,ha,he⟩ := u.powers hi (σ φ)
  obtain ⟨β,cb,hb,hf⟩ := u.powers hi (Y * σ φ)
  obtain ⟨τ,ct,ht,hx⟩ := u.replace σ α β hs ca cb ha hb he hf hc
  have hdet : GeneralLinearGroup.det.comp τ = GeneralLinearGroup.det.comp σ := by
    apply u.equal_on_generators (GeneralLinearGroup.continuous_det.comp ct)
      (GeneralLinearGroup.continuous_det.comp hs)
    · change GeneralLinearGroup.det (τ φ) = GeneralLinearGroup.det (σ φ)
      rw [hx,map_mul,hd,one_mul]
    · intro i h
      exact congrArg GeneralLinearGroup.det (ht i h)
  exact ⟨τ,ct,DFunLike.congr_fun hdet,ht,hx⟩

#print axioms frobenius_change
end NewProof.Local.Unramified
