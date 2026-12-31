module

public import NewProof.SelmerComparison

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Transport and localization of the local tests

We use functoriality of the local Tate pairings before applying
orthogonality. For the new prime, only the image of the allowed
primal submodule is required.
-/
noncomputable section
namespace NewProof.Selmer
variable {R A B C D Q : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup Q]

lemma transport_perp (P : Pairing R A B Q) (P' : Pairing R C D Q) (L : Submodule R A)
    (L' : Submodule R C) (t : A →ₗ[R] C) (d : B →ₗ[R] D)
    (map : L.map t = L') (natural : ∀ x y, P'.pair (t x) (d y) = P.pair x y) (y : B) :
    y ∈ perp P L ↔ d y ∈ perp P' L' := by
  rw [← map]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    rw [natural,h x hx]
  · intro h x hx
    rw [← natural]
    exact h _ ⟨x,hx,rfl⟩

namespace Action
variable {G U : Type} [Group G] [TopologicalSpace G] [Group U] [TopologicalSpace U]
  (T : Action R G) (f : U →* G) (hf : Continuous f)
  (x y : U) (tx : ∀ a, T.act (f x) a = a) (ty : ∀ a, T.act (f y) a = a)

/-- Frobenius and inertia coordinates on local H¹. -/
def coordinates : (T.restrict f hf).H1 →ₗ[R] T.M × T.M :=
  ((T.restrict f hf).eval x tx).prod ((T.restrict f hf).eval y ty)

lemma coordinates_res (z : T.H1) : T.coordinates f hf x y tx ty (T.res f hf z) =
    (T.eval (f x) tx z,T.eval (f y) ty z) := by
  obtain ⟨a,rfl⟩ := T.d.range.mkQ_surjective z
  rfl

end Action
namespace Inflation
variable {G H U : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group U] [TopologicalSpace U] {T : Action R G} {T' : Action R H}
  (E : Inflation T T') (f : U →* H) (hf : Continuous f)
  {g : G} (x y : U) (hg : ∀ a, T.act g a = a)
  (tx : ∀ a, T'.act (f x) a = a) (ty : ∀ a, T'.act (f y) a = a)
  (hx : E.q (f x) = g) (hy : E.q (f y) = 1)

include hx hy in
lemma coordinates_infl (z : T.H1) :
    T'.coordinates f hf x y tx ty (T'.res f hf (E.infl z)) =
    (E.coeff (T.eval g hg z),0) := by
  obtain ⟨a,rfl⟩ := T.d.range.mkQ_surjective z
  change (E.coeff (a.val (E.q (f x))),E.coeff (a.val (E.q (f y)))) =
    (E.coeff (a.val g),0)
  rw [hx,hy,cycle_one,map_zero]

end Inflation
#print axioms transport_perp
#print axioms Inflation.coordinates_infl
end NewProof.Selmer
