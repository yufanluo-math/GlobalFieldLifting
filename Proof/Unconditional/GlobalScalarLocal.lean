module

public import Unconditional.GlobalScalarRestriction
public import Unconditional.BrauerProcyclic
public import GlobalProof.Curve

@[expose] public section


/-!
# From the prescribed support to every prime

A class that is locally zero at primes in S is locally zero everywhere:
outside S the representing cocycle factors through the unramified
quotient. This also handles conjugated choices of local embeddings.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer NewProof.Moving.Number
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 115000
set_option Elab.async false

variable {K : Type} [Field K] {R : Type} [CommRing R] {m : ℕ} [NeZero m]
  {S : Finset (FinPrime K)} (M : Frame K)
local notation "Γ" => Gal(AlgebraicClosure K/K)
variable {A : Action R ((places K).group S)} (tr : ∀ g m, A.act g m = m)
    (z : A.Z2) (e : A.M ≃+ ZMod m) (chi : Gal(AlgebraicClosure K/K) →* (ZMod m)ˣ) (u : ∀ g, chi g = 1)

include M tr u in
theorem all_local (f : FinPrime K → Γ)
    (h : ∀ v ∈ S, A.res2 ((places K).localMap S v (f v)) ((places K).local_cont S v (f v))
      (A.d1.range.mkQ z) = 0) (v : FinPrime K) :
    Coboundary (chi.comp (D (base v)).subtype)
      (fun g h : D (base v) => readScalar z ((places K).proj S) e g.val h.val) := by
  let l := ((places K).proj S).comp (D (base v)).subtype
  have hl : Continuous l := ((places K).quotient S).continuous.comp continuous_subtype_val
  let ψ := chi.comp (D (base v)).subtype
  have eu (g : D (base v)) : ψ g = 1 := u g.val
  change Coboundary ψ (readScalar z l e)
  by_cases hv : v ∈ S
  · apply (read_boundary tr z l hl e ψ eu).mp
    apply restriction_conj tr z l hl ((places K).localMap S v (f v))
      ((places K).local_cont S v (f v)) ((places K).proj S (f v)) _ (h v hv)
    intro g
    rw [(places K).local_apply,inv_mul_cancel_right]
    rfl
  · letI : CompactSpace (D (base v)) := decomposition_compact K (base v).w
    letI : (I (base v)).Normal := I_normal _
    have lc : IsLocallyConstant ψ := by
      rw [show (ψ : D (base v) → (ZMod m)ˣ) = fun _ => 1 from funext eu]
      exact IsLocallyConstant.const 1
    refine Brauer.procyclic_boundary (M.degree (base v)) ψ lc (fun g _ => eu g)
      _ (read_lc z l hl e) ?_ (read_closed tr z l e ψ eu)
    intro a ha x y
    have h1 : l a = 1 := (places K).kill S v hv a ha
    simp only [readScalar,map_mul,h1,mul_one,and_self]

#print axioms all_local
end GlobalProof.FF.Kummer
end
