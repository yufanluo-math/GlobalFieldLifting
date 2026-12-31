module

public import NewProof.MovingNumberCyclic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Assembly of the fixed-Frobenius Kummer calculation on a decomposition subgroup. -/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}

open Inertia GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {ζ : AlgebraicClosure K} {ε : Gal(Ω/K) →* (ZMod m)ˣ}
  {inv : Invariants (M.sites Ω) m} [NeZero m]


theorem kummer (hz : IsPrimitiveRoot ζ m) (norm : M.NormalizedAt p m ζ)
    (hm : ∃ k, m = p^k) (act : ActsOnRoots ε) (lc : IsLocallyConstant ε)
    (law : CyclicLaw M p ζ inv) (v : FinPlace K) (hv : ¬ Above p v)
    (i : FinEmbedding Ω v) (z : ℤ) :
    let r := Branch.finite v i z
    Nonempty (Diagonal.Kummer (Closure v)ˣ (Mixed.localTame (M.sites Ω) r)
      (ε.comp ((M.sites Ω).decomp r).subtype) (localDegree m M v i z) (inv r)) := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let e := M.finiteEquiv v i z
  let r := Branch.finite v i z
  let A := (MulDistribMulAction.toMulAut (FinGroup v) (Closure v)ˣ).comp e.symm.toMonoidHom
  have fixed (a : (Closure v)ˣ) (ha : ∀ x, A x a = a) (g : FinGroup v) : g • a = a := by
    have he : e.symm (e g) • a = a := ha (e g)
    rwa [MulEquiv.symm_apply_apply] at he
  obtain ⟨u,hu,ord,tame⟩ := tame_root v hv (origin v i) hz norm
  refine ⟨{
    act := A
    orbit := fun b => (lc_orbit b).comp_continuous (M.continuous_finiteEquiv_symm v i z)
    μ := roots (hz.map_of_injective (origin v i).injective)
    inj := roots_inj _
    cyclo := ?_
    χlc := (lc.comp_continuous (show Continuous ((M.sites Ω).decomp r).subtype
      from continuous_subtype_val)).comp Units.val
    unram := ?_
    ulc := (degree_lc v).comp_continuous (M.continuous_finiteEquiv_symm v i z)
    hilbert90 := ?_
    v := localOrder v
    vdiv := fun a b ha hb => localOrder_div v a b (fixed a ha) (fixed b hb)
    root := u
    root_fixed := fun x => hu (e.symm x)
    uniformizer := ord
    tame := ?_
    units := ?_
    cyclic := fun a ha => cyclic hz law v hv i z a (fixed a ha)
  }⟩
  · intro x y
    obtain ⟨g,rfl⟩ := e.surjective x
    change e.symm (e g) • (roots (hz.map_of_injective (origin v i).injective) y).toMul = _
    rw [MulEquiv.symm_apply_apply]
    exact act_roots _ g _ (acts_local act hz v i g) y
  · intro x y
    rw [localDegree,Function.comp_apply,map_mul,degree_mul]
    rfl
  · intro c hc h
    obtain ⟨b,hb⟩ := hilbert90 (c ∘ e) (hc.comp_continuous (M.continuous_finiteEquiv v i z))
      (by
        intro g g'
        dsimp only [Function.comp_apply]
        rw [map_mul,h]
        change c (e g) * (e.symm (e g) • c (e g')) = _
        rw [MulEquiv.symm_apply_apply])
    refine ⟨b,?_⟩
    intro x
    obtain ⟨g,rfl⟩ := e.surjective x
    change c (e g) = (e.symm (e g) • b) / b
    rw [MulEquiv.symm_apply_apply]
    exact hb g
  · change (e.symm (e (M.tame v i)) • u) / u = _
    rw [MulEquiv.symm_apply_apply]
    exact tame
  · intro b hb v0
    change e.symm (e (M.tame v i)) • b = b
    rw [MulEquiv.symm_apply_apply]
    exact fixed_by_inertia v b hv hm (fixed _ hb) v0 _ (M.mem v (origin v i))

theorem scalar_facts (req : ContainsRequired p Sa) (hz : IsPrimitiveRoot ζ m)
    (norm : M.NormalizedAt p m ζ) (hm : ∃ k, m = p^k)
    (act : ActsOnRoots ε) (lc : IsLocallyConstant ε) (law : CyclicLaw M p ζ inv)
    (r : Branch K Ω) (hr : (M.sites Ω).prime r ∉ Sa) :
    ∃ u, Temporary.ScalarFacts (M.sites Ω) r ε inv u := by
  cases r with
  | infinite w j => exact (hr (req.2 w)).elim
  | finite v i z =>
    have hv : ¬ Above p v := fun h => hr (req.1 v h)
    refine ⟨localDegree m M v i z,M.free Sa req.2 _ hr,?_,?_,(Closure v)ˣ,inferInstance,
      kummer hz norm hm act lc law v hv i z⟩
    · change localDegree m M v i z (M.finiteEquiv v i z (M.frob v i z)) = 1
      rw [degree_read,degree_frob]
    · intro x hx
      obtain ⟨g,rfl⟩ := (M.finiteEquiv v i z).surjective x
      rw [degree_read]
      exact degree_zero v _ ((M.finiteEquiv_inertia v i z g).mp hx)

#print axioms kummer
#print axioms scalar_facts
end NewProof.Moving.Number
