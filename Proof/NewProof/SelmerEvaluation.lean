module

public import NewProof.SelmerFrame
public import NewProof.SelmerQuotients
public import NewProof.SelmerSummand

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Canonical evaluation and its two adjunctions

The dual lattice consists of linear forms on the primal lattice.
We descend evaluation to every power quotient and calculate the
transpose of reduction. No trace-form identification of the
trace-zero space with its own dual is used.
-/

noncomputable section
namespace NewProof.Selmer
open LiftingAudit.SeedRootPowerLayers

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {π : R} {j k : ℕ}

def lowerDual (π : R) (j : ℕ) :
    (V →ₗ[R] R) →ₗ[R] (PowerLayer (V := V) π j →ₗ[R] Coeff π j) where
  toFun := scalarEval π j
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := layerProjection_surjective π j x
    change Ideal.Quotient.mk _ ((f+g) x) = Ideal.Quotient.mk _ (f x) + Ideal.Quotient.mk _ (g x)
    rw [LinearMap.add_apply,map_add]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := layerProjection_surjective π j x
    change ((Ideal.span {π} : Ideal R)^j).mkQ (c • f x) =
      c • ((Ideal.span {π} : Ideal R)^j).mkQ (f x)
    rw [map_smul]

def evaluation (π : R) (j : ℕ) :
    PowerLayer (V := V) π j →ₗ[R] (PowerLayer (V := V →ₗ[R] R) π j →ₗ[R] Coeff π j) :=
  LinearMap.flip ((powerLattice π j).liftQ (lowerDual π j) (by
    rintro _ ⟨f,rfl⟩
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := layerProjection_surjective π j x
    change Ideal.Quotient.mk _ (π^j * f x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _))

lemma evaluation_mk (π : R) (j : ℕ) (x : V) (f : V →ₗ[R] R) :
    evaluation π j (layerProjection π j x) (layerProjection π j f) =
      Ideal.Quotient.mk _ (f x) := rfl

def scalarInc (π : R) {j k : ℕ} (h : j ≤ k) : Coeff π j →ₗ[R] Coeff π k :=
  ((Ideal.span {π} : Ideal R)^j).liftQ
    (((Ideal.span {π} : Ideal R)^k).mkQ.comp (π ^ (k-j) • LinearMap.id)) (by
      intro x hx
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
      obtain ⟨x,rfl⟩ := hx
      change Ideal.Quotient.mk _ (π^(k-j)*(π^j*x)) = 0
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h,Ideal.Quotient.eq_zero_iff_mem,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _)

lemma scalarInc_mk (π : R) (h : j ≤ k) (x : R) :
    scalarInc π h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (π^(k-j)*x) := rfl

lemma evaluation_incl (π : R) (h : j ≤ k)
    (x : PowerLayer (V := V) π k) (y : PowerLayer (V := V →ₗ[R] R) π j) :
    evaluation π k x (incl π h y) = scalarInc π h (evaluation π j (layerReduction π h x) y) := by
  obtain ⟨x,rfl⟩ := layerProjection_surjective π k x
  obtain ⟨y,rfl⟩ := layerProjection_surjective π j y
  rfl

#print axioms evaluation
#print axioms evaluation_incl
end NewProof.Selmer
