module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalUnramified
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section


/-!
# Degree on the automorphisms of an algebraic closure of a finite field

We use finite fields of every positive degree for the cyclic coordinates.
Compactness and the finite subextensions give density modulo the kernel
of the action on the residue field.
-/
noncomputable section
namespace GlobalProof.FF.ResidueDegree
open NewProof.Local
open scoped Classical
variable {k l : Type} [Field k] [Finite k] [Field l] [Algebra k l]
    {G : Type} [Group G] [TopologicalSpace G] {f : G →* Gal(l/k)} {φ : G}

theorem dense [CompactSpace G] [IsTopologicalGroup G] [Algebra.IsAlgebraic k l]
    (lc : ∀ z : l, IsLocallyConstant (fun g => f g z))
    (hf : ∀ z : l, f φ z = z ^ Nat.card k) :
    (Subgroup.closure (insert φ (f.ker : Set G))).topologicalClosure = ⊤ := by
  let H := Subgroup.closure (insert φ (f.ker : Set G))
  let B := H.topologicalClosure
  have incl : insert φ (f.ker : Set G) ⊆ (B : Set G) :=
    Set.Subset.trans Subgroup.subset_closure H.le_topologicalClosure
  have mem : φ ∈ B := incl (Set.mem_insert φ _)
  have ker : f.ker ≤ B := fun _ h => incl (Set.mem_insert_of_mem _ h)
  apply top_unique
  intro g _
  let C (x : l) := {y : G | f y x = f g x}
  have hC (x : l) : IsClosed (C x) := (lc x).isClosed_fiber _
  have hp (s : Finset l) : ((B : Set G) ∩ ⋂ x ∈ s, C x).Nonempty := by
    let E := IntermediateField.adjoin k (s : Set l)
    let : Finite (s : Set l) := s.finite_toSet.to_subtype
    let : FiniteDimensional k E :=
      IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
    let : Finite E := Module.finite_of_finite k
    let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    obtain ⟨n,hn⟩ := FiniteField.exists_forall_apply_eq_pow k (ringChar k) E ((f g).restrictNormal E)
    have iterate (m : ℕ) (x : l) : (f φ ^ m) x = x ^ Nat.card k ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,hf,← pow_mul,← pow_succ']
    refine ⟨φ^n,B.pow_mem mem _,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    let z : E := ⟨x,IntermediateField.subset_adjoin k (s : Set l) hx⟩
    have e := AlgEquiv.restrictNormal_commutes (f g) E z
    rw [hn,map_pow] at e
    change f (φ^n) x = f g x
    rw [map_pow,iterate]
    exact e
  obtain ⟨y,hy,he⟩ := H.isClosed_topologicalClosure.isCompact.inter_iInter_nonempty C hC hp
  have eq : f y = f g := DFunLike.ext _ _ (fun x => Set.mem_iInter.mp he x)
  have hk : g * y⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]
  exact (inv_mul_cancel_right g y) ▸ B.mul_mem (ker hk) hy

theorem coordinate [IsAlgClosed l] (lc : ∀ z : l, IsLocallyConstant (fun g => f g z))
    (hf : ∀ z : l, f φ z = z ^ Nat.card k) (m : ℕ) (hm : 0 < m) :
    ∃ ν : G →* Multiplicative (ZMod m),
      IsLocallyConstant ν ∧ f.ker ≤ ν.ker ∧ ν φ = Multiplicative.ofAdd 1 := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : NeZero m := ⟨hm.ne'⟩
  let : Fintype k := Fintype.ofFinite k
  let E := FiniteField.Extension k p m
  let j : E →ₐ[k] l := IsAlgClosed.lift
  let : Algebra E l := j.toRingHom.toAlgebra
  let : IsScalarTower k E l := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  let τ := FiniteField.Extension.frob k p m
  have ord : τ ^ m = 1 := by
    have e : orderOf τ = m :=
      (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k E).trans (FiniteField.finrank_extension k p m)
    exact (congrArg (fun n : ℕ => τ ^ n) e.symm).trans (pow_orderOf_eq_one τ)
  let c := cyclic τ m ord
  have hc : c (Multiplicative.ofAdd 1) = τ := cyclic_generator _ _ _
  have bij : Function.Bijective c := by
    let : Fintype (Multiplicative (ZMod m)) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_surjective_and_card c).mpr ⟨?_,?_⟩
    · intro σ
      obtain ⟨i,_,e⟩ := FiniteField.Extension.exists_frob_pow_eq k p m σ
      exact ⟨(Multiplicative.ofAdd (1 : ZMod m))^i,by rw [map_pow,hc]; exact e⟩
    · rw [Fintype.card_eq_nat_card,Nat.card_congr (Multiplicative.toAdd : _ ≃ ZMod m),
        Nat.card_eq_fintype_card,ZMod.card,FiniteField.card_algEquiv_extension]
  let e := MulEquiv.ofBijective c bij
  let r := (AlgEquiv.restrictNormalHom E).comp f
  have he (g : G) (y : E) : algebraMap E l (r g y) = f g (algebraMap E l y) :=
    AlgEquiv.restrictNormal_commutes (f g) E y
  refine ⟨e.symm.toMonoidHom.comp r,?_,?_,?_⟩
  · refine IsLocallyConstant.comp (f:=r) ?_ e.symm.toMonoidHom
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have ev : ∀ᶠ h in nhds g, ∀ y : E,
        f h (algebraMap E l y) = f g (algebraMap E l y) :=
      Filter.eventually_all.mpr (fun y => (lc _).eventually_eq g)
    filter_upwards [ev] with h h'
    exact DFunLike.ext _ _ fun y => (algebraMap E l).injective
      ((he h y).trans ((h' y).trans (he g y).symm))
  · intro g hg
    change e.symm.toMonoidHom (AlgEquiv.restrictNormalHom E (f g)) = 1
    rw [MonoidHom.mem_ker.mp hg,map_one,map_one]
  · change e.symm (r φ) = Multiplicative.ofAdd 1
    apply e.symm_apply_eq.mpr
    change r φ = c _
    rw [hc]
    apply DFunLike.ext
    intro y
    apply (algebraMap E l).injective
    rw [he,hf,show τ y = y ^ Nat.card k from FiniteField.Extension.frob_apply k p m,map_pow]

theorem unramified [CompactSpace G] [IsTopologicalGroup G] [Algebra.IsAlgebraic k l]
    [IsAlgClosed l] (lc : ∀ z : l, IsLocallyConstant (fun g => f g z))
    (hf : ∀ z : l, f φ z = z ^ Nat.card k) : Unramified f.ker φ :=
  ⟨dense lc hf,coordinate lc hf⟩

#print axioms unramified
end GlobalProof.FF.ResidueDegree
end
