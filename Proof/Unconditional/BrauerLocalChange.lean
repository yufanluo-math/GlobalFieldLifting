module

public import Unconditional.BrauerInflateBoth
public import Unconditional.BrauerConstantSymbol

@[expose] public section


/-! Local factor sets and changes of representative. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number NewProof.Temporary.PT
set_option maxHeartbeats 820000
set_option maxRecDepth 7000
set_option Elab.async false
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem change_read [IsSepClosure F E] (u v : TwoUnits F E)
    (hu : u ∈ brauerCycles F E) (b : Gal(E/F) → Eˣ) (lb : IsLocallyConstant b)
    (he : ∀ g h, v g h = u g h * (action F E g (b h) / b (g*h) * b g)) :
    brauerRead F E v = brauerRead F E u := by
  have hf : factor b ∈ brauerCycles F E :=
    ⟨factor_lc lc_orbit lb,factor_identity b⟩
  have eq : v = u * factor b := by
    funext g h
    rw [he]
    change _ = u g h * (b g * action F E g (b h) / b (g*h))
    rw [mul_comm (_ / _) (b g),← mul_div_assoc (b g)]
  have hv : v ∈ brauerCycles F E := eq.symm ▸ (brauerCycles F E).mul_mem hu hf
  exact (brauerRead_change F E u v hu hv b lb (fun g h => (he g h).symm)).symm

theorem closed_carry {m : ℕ} [NeZero m] (d : Gal(E/F) → ZMod m)
    (hd : IsLocallyConstant d) (add : ∀ g h, d (g*h) = d g + d h)
    (x : Eˣ) (fixed : ∀ g : Gal(E/F), g • x = x) :
    (fun g h => x ^ carry (d g) (d h)) ∈ brauerCycles F E := by
  constructor
  · exact NewProof.Moving.lc_pair (hd.comp_continuous continuous_fst)
      (hd.comp_continuous continuous_snd) (fun i j => x ^ carry i j)
  intro g h t
  change _ = (g • (x ^ carry (d h) (d t))) * _
  rw [smul_pow',fixed,← pow_add,← pow_add,add,add,carry_add]

variable (k : Type) [Field k] [Finite k] {K : Type} [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K] (m : ℕ) [NeZero m]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
    (a : Point K)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "A" => actualModel k₀ a

theorem localFactor_closed (x : Kˣ) (σ : Γ) :
    localFactor k m k₀ a x σ ∈ brauerCycles (A).F (A).E := by
  let d (g : Gal((A).E/(A).F)) :=
    (character k K m (σ * ((A).comparison.e g).val * σ⁻¹)).toAdd
  have hd : IsLocallyConstant d :=
    ((character_lc (K:=K) k m).comp_continuous
      ((continuous_const.mul (continuous_subtype_val.comp (A).comparison.he)).mul continuous_const)).comp
      Multiplicative.toAdd
  have add (g h) : d (g*h) = d g + d h := by
    unfold d
    rw [character_apply,character_apply,character_apply,deg_mul,mul_add]
  exact closed_carry d hd add (localUnit k₀ a x)
    (fun g => Units.ext (g.commutes (actualEmbedding k₀ a x.val)))

#print axioms change_read
#print axioms localFactor_closed
end GlobalProof.FF.Brauer
end
