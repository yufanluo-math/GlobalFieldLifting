module

public import GlobalProof.NormalizeCyclic

@[expose] public section


/-!
# The fixed-Frobenius Kummer calculation on a decomposition subgroup

The roots of units are fixed by inertia. The only orientation needed at
level m is the action of the chosen tame generator on one root of a
uniformizer.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E]
  {m : ℕ} [NeZero m]


namespace LocalRoot
variable {H : Type} [Group H] [TopologicalSpace H]
  {ω : H →* (ZMod m)ˣ} (a : LocalRoot F E ω) [NeZero (m : E)]
  {ν : BrauerAt F E →+ RationalCircle} {inv : (H → H → ZMod m) → ZMod m}

theorem kummer (norm : Cyclic ν m)
    (hi : ∀ c : scalarCycles ω, inv c.val = a.invariant ν ((scalarBoundaries _).mkQ c))
    (lc : IsLocallyConstant ω) (τ : H) (hτ : unramifiedDegree F E (a.equiv.symm τ) = 1)
    (hm : (m : 𝓀[F]) ≠ 0)
    (u : Eˣ) (hu : ∀ g : Gal(E/F), g • (u^m) = u^m) (val : order F (u^m) = 1)
    (tame : (a.equiv.symm τ • u) / u = (roots a.primitive 1).toMul) :
    Nonempty (Diagonal.Kummer Eˣ τ ω a.localDegree inv) := by
  let e := a.equiv
  let A := (MulDistribMulAction.toMulAut (Gal(E/F)) Eˣ).comp e.symm.toMonoidHom
  have fixed (b : Eˣ) (hb : ∀ x, A x b = b) (g : Gal(E/F)) : g • b = b := by
    have he : e.symm (e g) • b = b := hb (e g)
    rwa [MulEquiv.symm_apply_apply] at he
  refine ⟨{
    act := A
    orbit := fun b => (lc_orbit b).comp_continuous a.inverse
    μ := roots a.primitive
    inj := roots_inj _
    cyclo := ?_
    χlc := lc.comp Units.val
    unram := ?_
    ulc := (deg_lc F).comp_continuous a.inverse
    hilbert90 := ?_
    v := order F
    vdiv := fun b t hb ht => order_div F b t (fixed b hb) (fixed t ht)
    root := u
    root_fixed := fun x => hu (e.symm x)
    uniformizer := val
    tame := tame
    units := fun b hb hz => fixesUnit F b hm (fixed _ hb) hz _ hτ
    cyclic := fun b hb => a.cyclic norm hi b (fixed b hb)
  }⟩
  · intro x y
    obtain ⟨g,rfl⟩ := e.surjective x
    change e.symm (e g) • (roots a.primitive y).toMul = _
    rw [MulEquiv.symm_apply_apply]
    exact act_roots _ g _ (a.action g) y
  · intro x y
    rw [localDegree,map_mul,deg_mul]
    rfl
  · intro c hc h
    obtain ⟨b,hb⟩ := hilbert90 (c ∘ e) (hc.comp_continuous a.continuous)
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

#print axioms kummer
end LocalRoot
end GlobalProof.FF.Normalize
end
