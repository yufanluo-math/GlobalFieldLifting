module

public import GlobalProof.NormalizeBrauer
public import GlobalProof.NormalizeUnits

@[expose] public section


/-!
# Arithmetic normalization of the local invariant

Only its value on the standard carry factor set is an input. The invariant
on every cohomologous representative is deduced by descent.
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


def Cyclic (ν : BrauerAt F E →+ RationalCircle) (m : ℕ) [NeZero m] : Prop :=
  ∀ x : Eˣ, (∀ g : Gal(E/F), g • x = x) →
    ν (brauerRead F E (fun g h => x ^ carry (deg F E m g) (deg F E m h))) =
      embed m (order F x : ZMod m)

lemma cyclic_closed (m : ℕ) [NeZero m] (x : Eˣ) (fix : ∀ g : Gal(E/F), g • x = x) :
    (fun g h => x ^ carry (deg F E m g) (deg F E m h)) ∈ brauerCycles F E := by
  constructor
  · exact Moving.lc_pair ((deg_lc (F := F) (E := E) (m := m)).comp_continuous continuous_fst)
      ((deg_lc (F := F) (E := E) (m := m)).comp_continuous continuous_snd)
      (fun y z => x ^ carry y z)
  · intro g h k
    change _ = (g • (x ^ carry (deg F E m h) (deg F E m k))) * _
    rw [smul_pow',fix,← pow_add,← pow_add,deg_mul,deg_mul,carry_add]

namespace LocalRoot
variable {H : Type} [Group H] [TopologicalSpace H]
  {ω : H →* (ZMod m)ˣ} (a : LocalRoot F E ω) [NeZero (m : E)]
  {ν : BrauerAt F E →+ RationalCircle} {inv : (H → H → ZMod m) → ZMod m}

def localDegree (g : H) : ZMod m := deg F E m (a.equiv.symm g)

theorem cyclic (norm : Cyclic ν m)
    (hi : ∀ c : scalarCycles ω, inv c.val = a.invariant ν ((scalarBoundaries _).mkQ c))
    (x : Eˣ) (fix : ∀ g : Gal(E/F), g • x = x)
    (d : H → H → ℤ) (hd : ∀ y z, Diagonal.liftInt a.localDegree y +
      Diagonal.liftInt a.localDegree z - Diagonal.liftInt a.localDegree (y*z) = (m:ℤ)*d y z)
    (f : H → Eˣ) (hf : IsLocallyConstant f)
    (c : H → H → ZMod m) (hc : IsLocallyConstant (Function.uncurry c))
    (eq : ∀ y z, (roots a.primitive (c y z)).toMul *
      (f y * (a.equiv.symm y • f z) / f (y*z)) = x^d y z) :
    inv c = (order F x : ZMod m) := by
  have he (g h : Gal(E/F)) :
      (roots a.primitive (c (a.equiv g) (a.equiv h))).toMul *
        factor (f ∘ a.equiv) g h = x^carry (deg F E m g) (deg F E m h) := by
    have t := hd (a.equiv g) (a.equiv h)
    simp only [Diagonal.liftInt,localDegree,← map_mul a.equiv,
      MulEquiv.symm_apply_apply,deg_mul] at t
    have e := eq (a.equiv g) (a.equiv h)
    rw [carry_eq _ _ _ t,zpow_natCast,MulEquiv.symm_apply_apply,← map_mul a.equiv] at e
    exact e
  have cl := scalar_closed (ω.comp a.equiv.toMonoidHom) (roots a.primitive) (roots_inj _)
    (fun g y => act_roots a.primitive g _ (a.action g) y)
    (deg F E m) (deg_mul F) x fix (f ∘ a.equiv) (fun g h => c (a.equiv g) (a.equiv h)) he
  have cl' : Closed ω c := by
    intro y z w
    obtain ⟨g,rfl⟩ := a.equiv.surjective y
    obtain ⟨h,rfl⟩ := a.equiv.surjective z
    obtain ⟨k,rfl⟩ := a.equiv.surjective w
    have t := cl g h k
    simp only [map_mul] at t
    exact t
  apply embed_inj m
  have hi' : inv c = a.invariant ν ((scalarBoundaries _).mkQ ⟨c,hc,cl'⟩) := hi ⟨c,hc,cl'⟩
  rw [hi',a.invariant_apply,← norm x fix]
  apply congrArg ν
  refine brauerRead_change F E _ _ (a.closed _) (cyclic_closed m x fix)
    (f ∘ a.equiv) (hf.comp_continuous a.continuous) ?_
  intro g h
  rw [← he]
  change _ * ((g • (f ∘ a.equiv) h) / (f ∘ a.equiv) (g*h) * (f ∘ a.equiv) g) = _
  rw [mul_comm (_ / _),← mul_div_assoc]
  rfl

#print axioms cyclic
end LocalRoot
end GlobalProof.FF.Normalize
end
