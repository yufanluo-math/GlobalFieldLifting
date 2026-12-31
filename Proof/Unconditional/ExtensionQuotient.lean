module

public import Unconditional.ExtensionKernel
public import Unconditional.ExtensionField

@[expose] public section


/-!
# Topological identification of the finite-index subgroup
-/
noncomputable section
namespace GlobalProof.FF.Extension
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 145000
set_option Elab.async false

variable {K : Type} [Field K] {S : Finset (FinPrime K)}

section iso
variable (E : IntermediateField K (AlgebraicClosure K))
  {T : Finset (FinPrime E)} {J : Subgroup ((places K).group S)}
  (ht : ∀ w, w ∈ T ↔ Above E S w)
  (cut : E.fixingSubgroup = J.comap ((places K).proj S))
  (F : Type) [Field F] [Finite F] [Infinite K] [Algebra (RatFunc F) E] [FunctionField F E]
local notation "Λ" => Gal(AlgebraicClosure E/E)

include ht cut F in
theorem exists_iso :
    ∃ e : (places E).group T ≃* J, Continuous e ∧ Continuous e.symm ∧
      ∀ g : Λ, (e ((places E).proj T g)).val = (places K).proj S (up E g) := by
  letI : CompactSpace Λ := ag_compact E
  let r : Λ →* J := (((places K).proj S).comp (up E)).codRestrict J
    (fun g => (over_range E cut _).mp ⟨g,rfl⟩)
  have hr : Continuous r :=
    (((places K).quotient S).continuous.comp (up_continuous E)).subtype_mk _
  have eq (g : Λ) : r g = 1 ↔ (places E).proj T g = 1 := by
    rw [Subtype.ext_iff]
    exact kernel_eq E ht cut F g
  let l : (places E).group T →* J := QuotientGroup.lift ((places E).kernel T) r (by
    intro g hg
    apply (eq g).mpr
    rw [← (places E).proj_ker] at hg
    exact hg)
  have hl (g : Λ) : l ((places E).proj T g) = r g := rfl
  have cont : Continuous l := ((places E).quotient T).continuous_iff.mpr hr
  have inj : Function.Injective l := by
    intro a b h
    obtain ⟨a,rfl⟩ := ((places E).quotient T).surjective a
    obtain ⟨b,rfl⟩ := ((places E).quotient T).surjective b
    rw [hl,hl] at h
    rw [← inv_mul_eq_one,← map_inv,← map_mul,← eq,map_mul,map_inv,h,inv_mul_cancel]
  have onto : Function.Surjective l := by
    rintro ⟨t,ht'⟩
    obtain ⟨s,rfl⟩ := ((places K).quotient S).surjective t
    obtain ⟨g,hg⟩ := (over_range E cut _).mpr ht'
    exact ⟨(places E).proj T g,Subtype.ext (congrArg ((places K).proj S) hg)⟩
  let e := MulEquiv.ofBijective l ⟨inj,onto⟩
  have c : Continuous e.toEquiv := cont
  exact ⟨e,cont,c.continuous_symm_of_equiv_compact_to_t2,fun _ => rfl⟩

end iso

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]

omit [Finite F] in
theorem tower (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra (RatFunc F) E] [IsScalarTower (RatFunc F) K E] : FunctionField F E :=
  Module.Finite.trans K E

variable {p : ℕ} [Fact p.Prime] (c : Cross K p) (ns : S.Nonempty)
  (J : Subgroup ((places K).group S)) (ho : IsOpen (J : Set ((places K).group S)))
  (hmu : ∀ g : Gal(AlgebraicClosure K/K), (places K).proj S g ∈ J →
    ∀ z : AlgebraicClosure K, z^p = 1 → g z = z)

include c ns ho hmu in
theorem exists_model : Nonempty (Model F K p J) := by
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
  obtain ⟨e,ce,cs,_⟩ := exists_iso E ht he F
  exact ⟨{ E := E, cross := cross E c, root := rt, T := T, ne := nt, e := e, ce := ce, cs := cs }⟩

#print axioms exists_model
end GlobalProof.FF.Extension
end
