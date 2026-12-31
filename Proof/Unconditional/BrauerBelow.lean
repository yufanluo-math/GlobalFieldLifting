module

public import Unconditional.BrauerTransport

@[expose] public section


/-! The primes of the extension above a base prime form one orbit. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField IsLocalRing
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 810000
variable {k : Type} [Field k] [Finite k] (K : Type) [Field K] [Infinite K]
  {E : Type} [Field E] [Algebra k K] [Algebra k E] [IsFunctionField k E]
  [Algebra K E] [IsScalarTower k K E]

def below (w : Place k E) : Place k K where
  ring := w.ring.comap (algebraMap K E)
  ne_top := by
    intro h
    have hr (x : K) : algebraMap K E x ∈ w.ring :=
      show x ∈ w.ring.comap (algebraMap K E) by rw [h]; exact ValuationSubring.mem_top _
    let f : K →+* ResidueField w.ring := (residue w.ring).comp
      ((algebraMap K E).codRestrict w.ring hr)
    letI : Finite (ResidueField w.ring) := Module.finite_of_finite k
    letI : Finite K := Finite.of_injective f f.injective
    exact _root_.not_finite K
  algebraMap_mem x := by
    change algebraMap K E (algebraMap k K x) ∈ w.ring
    rw [← IsScalarTower.algebraMap_apply]
    exact w.algebraMap_mem _

theorem below_turn (g : Gal(E/K)) (w : Place k E) : below K (turn g w) = below K w := by
  apply Place.ext
  apply ValuationSubring.ext
  intro x
  change g (algebraMap K E x) ∈ w.ring ↔ algebraMap K E x ∈ w.ring
  rw [g.commutes]

theorem below_surj : Function.Surjective (below (k:=k) (E:=E) K) := by
  intro v
  obtain ⟨u,hu⟩ := Chebo.prolong (L:=E) v.ring
  have nz : u ≠ ⊤ := by
    rintro rfl
    apply v.ne_top
    rw [← hu]
    exact top_unique (fun x _ => ValuationSubring.mem_top (algebraMap K E x))
  have hc (x : k) : algebraMap k E x ∈ u := by
    rw [IsScalarTower.algebraMap_apply k K E]
    exact show algebraMap k K x ∈ u.comap (algebraMap K E) by rw [hu]; exact v.algebraMap_mem x
  exact ⟨⟨u,nz,hc⟩,Place.ext hu⟩

variable [FiniteDimensional K E] [IsGalois K E]

theorem orbit_of_below (w u : Place k E) (he : below K w = below K u) :
    ∃ g : Gal(E/K), turn g w = u := by
  have witness (g : Gal(E/K)) : ∃ x, (g x ∈ w.ring ↔ x ∈ u.ring) → turn g w = u := by
    by_cases h : turn g w = u
    · exact ⟨0,fun _ => h⟩
    have h' : ¬ ∀ x, g x ∈ w.ring ↔ x ∈ u.ring :=
      fun H => h (Place.ext (ValuationSubring.ext _ _ H))
    obtain ⟨x,hx⟩ := not_forall.mp h'
    exact ⟨x,fun H => (hx H).elim⟩
  choose b hb using witness
  obtain ⟨g,hg⟩ := Prolong.finite_conjugacy (K:=K) u.ring w.ring
    (congrArg Place.ring he.symm) (Finset.univ.image b)
  exact ⟨g,hb g (hg _ (Finset.mem_image_of_mem b (Finset.mem_univ g)))⟩

theorem below_finite (v : Place k K) : Set.Finite {w : Place k E | below K w = v} := by
  obtain ⟨u,rfl⟩ := below_surj (k:=k) (E:=E) K v
  refine (Set.finite_range (fun g : Gal(E/K) => turn g u)).subset ?_
  intro w hw
  exact orbit_of_below K u w (Eq.symm hw)

#print axioms below_finite
end GlobalProof.FF.Brauer
end
