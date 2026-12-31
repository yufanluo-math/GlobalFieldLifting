module

public import Unconditional.ExtensionQuotient
public import Unconditional.ExtensionOrbits

@[expose] public section


/-!
# Compatible finite-index restriction

For each prime of the extension, compare its chosen prolongation to
the base prolongation by a conjugation. The resulting local homomorphism
commutes with the quotient isomorphism.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open scoped Pointwise Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false

variable {K : Type} [Field K] {S : Finset (FinPrime K)}

section restriction
variable (E : IntermediateField K (AlgebraicClosure K))
  {T : Finset (FinPrime E)} {J : Subgroup ((places K).group S)}
  (ht : ∀ w, w ∈ T ↔ Above E S w)
  (F : Type) [Field F] [Finite F] [Infinite K] [Algebra (RatFunc F) E] [FunctionField F E]
  (e : (places E).group T ≃* J)
  (he : ∀ g : Gal(AlgebraicClosure E/E), (e ((places E).proj T g)).val = (places K).proj S (up E g))

include ht F he in
theorem local_image (w : T) : ∃ (v : S) (a : (places K).group S)
    (l : localGroup w.val →* localGroup v.val), Continuous l ∧ ∀ g,
      (e ((places E).proj T g.val)).val = a * ((places K).proj S (l g).val) * a⁻¹ := by
  obtain ⟨a,link,eq⟩ := point_below E F (base w.val)
  have hv : a.v ∈ S := (prime_above E S a).mp ((ht _).mp (by rw [eq]; exact w.property))
  obtain ⟨t,et⟩ := transitive K a (base a.v) rfl
  let l := (conj et).comp link.localMap
  refine ⟨⟨a.v,hv⟩,(places K).proj S t⁻¹,l,(conj_cont et).comp link.localMap_continuous,?_⟩
  intro g
  rw [he]
  change _ = (places K).proj S t⁻¹ *
    (places K).proj S (t * up E g.val * t⁻¹) * ((places K).proj S t⁻¹)⁻¹
  rw [← map_inv,← map_mul,← map_mul,inv_inv,mul_assoc t,inv_mul_cancel_left,inv_mul_cancel_right]

end restriction

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    {p : ℕ} [Fact p.Prime] (c : Cross K p) (ns : S.Nonempty)
    (J : Subgroup ((places K).group S)) (ho : IsOpen (J : Set ((places K).group S)))
    (hmu : ∀ g : Gal(AlgebraicClosure K/K), (places K).proj S g ∈ J →
      ∀ z : AlgebraicClosure K, z^p = 1 → g z = z)

include c ns ho hmu in
theorem exists_compatible : ∃ M : Model F K p J, Compatible M := by
  obtain ⟨E,fE,rt,he⟩ := finite_field c J ho hmu
  letI : Infinite (RatFunc F) := RatFunc.transcendental_X.infinite
  letI : Infinite K := Infinite.of_injective (algebraMap (RatFunc F) K) (algebraMap (RatFunc F) K).injective
  letI : Algebra (RatFunc F) E :=
    ((algebraMap K E).comp (algebraMap (RatFunc F) K)).toAlgebra
  letI : IsScalarTower (RatFunc F) K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FunctionField F E := tower F (K := K) E
  let T := (finite_above E F S).toFinset
  have ht (w : FinPrime E) : w ∈ T ↔ Above E S w := Set.Finite.mem_toFinset _
  have nt : T.Nonempty := by
    obtain ⟨v,hv⟩ := ns
    exact ⟨prime E (base v),(ht _).mpr ((prime_above E S _).mpr hv)⟩
  obtain ⟨e,ce,cs,act⟩ := exists_iso E ht he F
  let M : Model F K p J :=
    { E := E, cross := cross E c, root := rt, T := T, ne := nt, e := e, ce := ce, cs := cs }
  exact ⟨M,local_image E ht F e act,exists_marks E ht he⟩

#print axioms exists_compatible
end GlobalProof.FF.Extension
end
