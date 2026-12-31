module

public import NewProof.TemporaryCyclicClosed
public import NewProof.TemporaryScalarH2

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The invariant of a cyclic algebra on scalar cohomology

The class of an unramified cyclic algebra of degree m and parameter a
has invariant ord(a) modulo m, with arithmetic Frobenius. Membership
in the class is expressed using the usual multiplicative factor set.
-/
noncomputable section
namespace NewProof.Temporary.PT
open NumberField NewProof.Local Moving.Number Inertia
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p m : ℕ} [NeZero m] {M : Orientation K} {ε : Gal(Ω/K) →* (ZMod m)ˣ}
    {ζ : AlgebraicClosure K}
local notation "A" => ZMod m

def IsCyclicClass (M : Orientation K) (ε : Gal(Ω/K) →* Aˣ)
    (ζ : AlgebraicClosure K) (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ)
    (a : v.adicCompletion K)
    (C : scalarH2 (ε.comp ((M.sites Ω).decomp (.finite v i z)).subtype)) : Prop :=
  let e := M.finiteEquiv v i z
  ∃ c : scalarCycles (ε.comp ((M.sites Ω).decomp (.finite v i z)).subtype),
    (scalarBoundaries _).mkQ c = C ∧
    ∃ f : FinGroup v → (Closure v)ˣ, IsLocallyConstant f ∧
    ∀ x y : FinGroup v, (origin v i ζ)^(c.val (e x) (e y)).val *
      ((f x).val * x (f y).val / (f (x*y)).val) =
        (algebraMap (v.adicCompletion K) (Closure v) a)^
          (carry (degree m v x) (degree m v y))

def Cyclic (M : Orientation K) (p : ℕ) (ζ : AlgebraicClosure K)
    (I : ScalarInvariants (M.sites Ω) ε) : Prop :=
  ∀ (v : FinPlace K), ¬ Above p v → ∀ (i : FinEmbedding Ω v) (z : ℤ),
    ∀ a : v.adicCompletion K, a ≠ 0 → ∀ C, IsCyclicClass M ε ζ v i z a C →
      I (.finite v i z) C = ((-WithZero.log (Valued.v a) : ℤ) : A)

theorem Cyclic.law {I : ScalarInvariants (M.sites Ω) ε}
    (H : Cyclic M p ζ I) (act : ActsOnRoots ε) (hz : IsPrimitiveRoot ζ m) :
    CyclicLaw M p ζ (extended I) := by
  intro v hv i z r e a ha f hf c hc eq
  let a' := Units.mk0 (algebraMap (v.adicCompletion K) (Closure v) a)
    ((map_ne_zero_iff _ (algebraMap (v.adicCompletion K) (Closure v)).injective).mpr ha)
  have fix (g : FinGroup v) : g • a' = a' := by
    apply Units.ext
    exact g.commutes a
  let q := hz.map_of_injective (origin v i).injective
  have he (x y : FinGroup v) :
      (roots q (c (e x) (e y))).toMul * factor f x y =
        a'^carry (degree m v x) (degree m v y) := by
    apply Units.ext
    rw [Units.val_mul,roots_val,Units.val_pow_eq_pow_val,factor,Units.val_div_eq_div_val,Units.val_mul]
    exact eq x y
  have cl := scalar_closed (ε.comp (atFin i)) (roots q) (roots_inj q)
    (fun x y => act_roots q x _ (acts_local act hz v i x) y)
    (degree m v) (degree_mul v) a' fix f (fun x y => c (e x) (e y)) he
  have cl' : Closed (ε.comp ((M.sites Ω).decomp r).subtype) c := by
    intro x y w
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨u',rfl⟩ := e.surjective y
    obtain ⟨u'',rfl⟩ := e.surjective w
    have h := cl u u' u''
    simp only [map_mul] at h
    exact h
  rw [extended_eq I r c hc cl']
  exact H v hv i z a ha _ ⟨⟨c,hc,cl'⟩,rfl,f,hf,eq⟩

#print axioms Cyclic.law
end NewProof.Temporary.PT
end
