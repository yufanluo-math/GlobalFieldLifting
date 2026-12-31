module

public import Unconditional.BrauerScaled
public import Unconditional.BrauerConstantCharacter
public import Unconditional.BrauerPlace
public import GlobalProof.LocalClosureActual

@[expose] public section


/-! Evaluation of the restriction of a global cyclic algebra split
by a constant-field extension. The representative is a factor set
on the absolute Galois group. Conjugating the decomposition group
does not affect the computation. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel Normalize
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable (k : Type) [Field k] [Finite k] {K : Type} [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K] (m : ℕ) [NeZero m]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

def character (K : Type) [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K] (m : ℕ) [NeZero m] :
    Gal(AlgebraicClosure K/K) →* Multiplicative (ZMod m) :=
  (constant_character k K m).choose

theorem character_lc : IsLocallyConstant (character k K m) :=
  (constant_character k K m).choose_spec.1

theorem character_apply {a : Point K} {F E : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [Algebra F E]
    [IsSepClosure F E] (C : LocalComparison a F E) (σ : Γ) (g : Gal(E/F)) :
    (character k K m (σ * (C.e g).val * σ⁻¹)).toAdd =
      (intrinsicPrime k a.v).deg * deg F E m g := by
  rw [map_mul (character k K m),map_mul (character k K m),map_inv (character k K m),mul_comm (character k K m σ),mul_inv_cancel_right]
  exact (constant_character k K m).choose_spec.2.1 C g

def cyclicFactor (x : Kˣ) : TwoUnits K Ω :=
  let ν := character k K m
  let u : Ωˣ := Units.map (algebraMap K Ω) x
  fun g h => u ^ carry (ν g).toAdd (ν h).toAdd

theorem cyclicFactor_closed (x : Kˣ) : cyclicFactor k m x ∈ brauerCycles K Ω := by
  let ν := character k K m
  let u : Ωˣ := Units.map (algebraMap K Ω) x
  have hl : IsLocallyConstant ν := character_lc k m
  have fixed (g : Γ) : g • u = u := Units.ext (g.commutes x.val)
  constructor
  · exact Moving.lc_pair (hl.comp_continuous continuous_fst) (hl.comp_continuous continuous_snd)
      (fun y z => u ^ carry y.toAdd z.toAdd)
  · intro g h t
    change u ^ carry (ν g).toAdd (ν h).toAdd * u ^ carry (ν (g*h)).toAdd (ν t).toAdd =
      (g • (u ^ carry (ν h).toAdd (ν t).toAdd)) * u ^ carry (ν g).toAdd (ν (h*t)).toAdd
    rw [smul_pow',fixed,← pow_add,← pow_add,map_mul ν,map_mul ν]
    exact congrArg (fun n : ℕ => u ^ n) (carry_add (ν g).toAdd (ν h).toAdd (ν t).toAdd)

variable (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
    (a : Point K)
local notation "A" => actualModel k₀ a

def localUnit (x : Kˣ) : (A).Eˣ :=
  Units.map (algebraMap (A).F (A).E) (Units.map (actualEmbedding k₀ a).toMonoidHom x)

theorem localUnit_value (x : Kˣ) :
    (A).comparison.j (localUnit k₀ a x).val = (A).comparison.B (algebraMap K Ω x.val) := by
  change (A).comparison.j (algebraMap (A).F (A).E (actualEmbedding k₀ a x.val)) = _
  rw [AlgHom.commutes,actualModel_commutes]

theorem localUnit_order (x : Kˣ) :
    order (A).F (localUnit k₀ a x) = (intrinsicPrime k a.v).ord x.val := by
  rw [order,fromFixed_eq (A).F _ (a:=actualEmbedding k₀ a x.val) rfl]
  exact ord_dense (intrinsicPrime k a.v) (actualEmbedding k₀ a)
    (actualModel_dense k₀ a) (actualModel_comap k₀ a) x.val

def localFactor (x : Kˣ) (σ : Γ) : TwoUnits (A).F (A).E :=
  let ν := character k K m
  fun g h => localUnit k₀ a x ^ carry
    (ν (σ * ((A).comparison.e g).val * σ⁻¹)).toAdd (ν (σ * ((A).comparison.e h).val * σ⁻¹)).toAdd

theorem localFactor_value (x : Kˣ) (σ : Γ) (g h : Gal((A).E/(A).F)) :
    (A).comparison.j (localFactor k m k₀ a x σ g h).val =
      (A).comparison.B (σ⁻¹ (cyclicFactor k m x (σ * ((A).comparison.e g).val * σ⁻¹)
        (σ * ((A).comparison.e h).val * σ⁻¹)).val) := by
  unfold localFactor cyclicFactor
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,map_pow,map_pow,
    localUnit_value]
  exact congrArg (fun z => (A).comparison.B z ^ _) ((σ⁻¹).commutes x.val).symm

theorem localFactor_invariant (x : Kˣ) (σ : Γ) :
    inv (A).F (A).E (brauerRead (A).F (A).E (localFactor k m k₀ a x σ)) =
      embed m (((intrinsicPrime k a.v).ord x.val : ZMod m) * (intrinsicPrime k a.v).deg) := by
  let f := AddMonoidHom.mulLeft ((intrinsicPrime k a.v).deg : ZMod m)
  have fix (g : Gal((A).E/(A).F)) : g • localUnit k₀ a x = localUnit k₀ a x :=
    Units.ext (g.commutes (actualEmbedding k₀ a x.val))
  have he := scaled_cyclic f _ fix
  have eq : f 1 = (intrinsicPrime k a.v).deg := mul_one _
  rw [eq,localUnit_order k] at he
  unfold localFactor
  simp only [character_apply]
  exact he

#print axioms cyclicFactor_closed
#print axioms localFactor_value
#print axioms localFactor_invariant
end GlobalProof.FF.Brauer
end
