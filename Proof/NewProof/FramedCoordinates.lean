module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalPadic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local coordinates as coordinates on representations

Equality on the finite tuple determines the whole lift. We verify
uniqueness of every nearby representation with given entry tuple
and compute the actual rank of the parametrization's derivative.
-/
noncomputable section
namespace NewProof.Framed
open Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit Filter Topology IsLocalRing
open scoped Classical Padic
set_option maxRecDepth 6400
set_option maxHeartbeats 780000
variable {p : ℕ} [Fact p.Prime] {n k G : Type} [Fintype n] [DecidableEq n]
    [Field k] [CharP k p] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {β : G →* GL n k} {T : Finset G} {R E : Type} [NontriviallyNormedField E]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    {j : k →+* ResidueField R} {ψ : G →* Rˣ} {ρ₀ : G →* GL n R}
    {incl : R →+* E} {π : R} (hin : Function.Injective incl)
    (hπ : principalAdicIdeal π = maximalIdeal R) (hi : IsAdic (maximalIdeal R))
    (gen : Generates p β T)

include hin hπ hi gen in
omit [IsTopologicalRing R] in
theorem determine_lift {ρ σ : G →* GL n R} (r : Lifts β j ψ ρ) (s : Lifts β j ψ σ)
    (he : entries incl T ρ = entries incl T σ) : ρ = σ := by
  have hd : IsClosed (ρ.eqLocus σ : Set G) := isClosed_eq r.1 s.1
  have hg : Subgroup.closure ((T : Set G) ∪ (commonKernel p β : Set G)) ≤ ρ.eqLocus σ := by
    apply (Subgroup.closure_le _).mpr
    rintro g (h | h)
    · change ρ g = σ g
      exact GeneralLinearGroup.ext fun a b => hin (congrFun he (⟨g,h⟩,a,b))
    · change ρ g = σ g
      have hr := MonoidHom.mem_ker.mp (Local.kernel_of_lift hπ hi r h)
      have hs := MonoidHom.mem_ker.mp (Local.kernel_of_lift hπ hi s h)
      exact hr.trans hs.symm
  have hall := Subgroup.topologicalClosure_minimal _ hg hd
  rw [show _ = ⊤ from gen] at hall
  exact DFunLike.ext _ _ (fun g => hall (Subgroup.mem_top g))

variable {u : Type} [Fintype u] (C : EntryParameters incl β j ψ T u ρ₀)

theorem rank_coordinates {G₁ k₁ O : Type} [Group G₁] [TopologicalSpace G₁] [Field k₁]
    [CommRing O] [IsLocalRing O] [TopologicalSpace O]
    {T : Finset G₁} {incl : O →+* E} {ρ₀ : G₁ →* GL n O} {β₁ : G₁ →* GL n k₁}
    {j₁ : k₁ →+* ResidueField O} {ψ₁ : G₁ →* Oˣ}
    (C : EntryParameters incl β₁ j₁ ψ₁ T u ρ₀) :
    Module.finrank E (fderiv E C.χ (entries incl T ρ₀ ∘ C.pick)).toLinearMap.range =
      Fintype.card u := by
  have hinj := Local.injective_of_coordinates C.pick C.analytic (C.forward.mono fun _ h => h.1)
  exact (LinearMap.finrank_range_of_inj (f:=(fderiv E C.χ
    (entries incl T ρ₀ ∘ C.pick)).toLinearMap) hinj).trans (Module.finrank_pi E)

include hin hπ hi gen in
omit [IsTopologicalRing R] in
theorem unique_nearby :
    ∀ᶠ y in 𝓝 (entries incl T ρ₀ ∘ C.pick), C.χ y ∘ C.pick = y ∧
      ∃! ρ : G →* GL n R, Lifts β j ψ ρ ∧ entries incl T ρ = C.χ y := by
  refine C.forward.mono ?_
  rintro y ⟨e,ρ,hρ,h⟩
  exact ⟨e,ρ,⟨hρ,h⟩,fun σ hs => determine_lift hin hπ hi gen hs.1 hρ (hs.2.trans h.symm)⟩

#print axioms determine_lift
#print axioms rank_coordinates
#print axioms unique_nearby
end NewProof.Framed
end
