module

public import Unconditional.BrauerKernelH90
public import Unconditional.BrauerGeoDescent
public import Unconditional.BrauerConstantSymbol

@[expose] public section


/-! Transport factor sets and splitting cochains to the separable
closure, where ordinary infinite Galois theory applies. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Temporary.PT NewProof.Moving.Number
set_option Elab.async false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 150000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "S" => LocalClosure.Sep K
local notation "H" => Gal(LocalClosure.Sep K/K)
local notation "R" => LocalClosure.restriction K

def includeUnit : (LocalClosure.Sep K)ˣ →* Ωˣ :=
  Units.map (algebraMap (LocalClosure.Sep K) Ω)

theorem include_inj : Function.Injective (includeUnit (K:=K)) := by
  intro x y eq
  exact Units.ext ((algebraMap (LocalClosure.Sep K) Ω).injective (congrArg Units.val eq))

def sepUnit (x : Ωˣ) : (LocalClosure.Sep K)ˣ := by
  classical
  by_cases h : IsSeparable K x.val
  · let y : LocalClosure.Sep K := ⟨x.val,mem_separableClosure_iff.mpr h⟩
    exact Units.mk0 y (fun he => x.ne_zero (congrArg Subtype.val he))
  exact 1

theorem sepUnit_value (x : Ωˣ) (h : IsSeparable K x.val) :
    includeUnit (sepUnit x) = x := by
  unfold sepUnit
  simp only [dif_pos h]
  exact Units.ext rfl

theorem include_smul (g : H) (x : (LocalClosure.Sep K)ˣ) :
    includeUnit (g • x) = action K Ω ((R).symm g) (includeUnit x) :=
  Units.ext (LocalClosure.extension_apply K g x.val).symm

theorem include_factor (b : H → (LocalClosure.Sep K)ˣ) (g h : H) :
    includeUnit (factor b g h) = includeUnit (b g) *
      action K Ω ((R).symm g) (includeUnit (b h)) / includeUnit (b (g*h)) := by
  rw [factor,map_div,map_mul,include_smul]

theorem sep_cyclic {m : ℕ} [NeZero m] (ν : Γ →* Multiplicative (ZMod m))
    (lc : IsLocallyConstant ν) (onto : Function.Surjective ν)
    (z : brauerCycles K Ω) (hz : ∀ g h, IsSeparable K (z.val g h).val)
    (b : Γ → Ωˣ) (lb : IsLocallyConstant b) (bs : ∀ g, IsSeparable K (b g).val)
    (hb : ∀ g h, ν g = 1 → ν h = 1 →
      z.val g h = action K Ω g (b h) / b (g*h) * b g) :
    ∃ (x : Kˣ) (a : Γ → Ωˣ), IsLocallyConstant a ∧ (∀ g, IsSeparable K (a g).val) ∧
      ∀ g h, z.val g h = (Units.map (algebraMap K Ω) x : Ωˣ) ^
        carry (ν g).toAdd (ν h).toAdd * (action K Ω g (a h) / a (g*h) * a g) := by
  let ν' := ν.comp (R).symm.toMonoidHom
  let z' (g h : H) := sepUnit (z.val ((R).symm g) ((R).symm h))
  let b' (g : H) := sepUnit (b ((R).symm g))
  have lz : IsLocallyConstant (Function.uncurry z') :=
    (z.property.1.comp_continuous
      ((LocalClosure.extension_continuous K).prodMap (LocalClosure.extension_continuous K))).comp sepUnit
  have lb' : IsLocallyConstant b' :=
    (lb.comp_continuous (LocalClosure.extension_continuous K)).comp sepUnit
  have ez (g h) : includeUnit (z' g h) = z.val ((R).symm g) ((R).symm h) := sepUnit_value _ (hz _ _)
  have eb (g) : includeUnit (b' g) = b ((R).symm g) := sepUnit_value _ (bs _)
  have coc : Cocycle z' := by
    intro g h t
    apply include_inj
    rw [map_mul includeUnit,map_mul includeUnit,include_smul,ez,ez,ez,ez,map_mul (R).symm,map_mul (R).symm]
    exact z.property.2 _ _ _
  have tr (g h : H) (hg : ν' g = 1) (hh : ν' h = 1) : z' g h = factor b' g h := by
    apply include_inj
    rw [ez,include_factor,eb,eb,eb,map_mul,hb ((R).symm g) ((R).symm h) hg hh,mul_comm,← mul_div_assoc]
  obtain ⟨x,a,la,ha⟩ := cyclic_galois ν' (lc.comp_continuous (LocalClosure.extension_continuous K))
    (onto.comp (R).symm.surjective) z' lz coc b' lb' tr
  let f (g : Γ) := includeUnit (a ((R) g))
  refine ⟨x,f,(la.comp_continuous (LocalClosure.restriction_continuous K)).comp includeUnit,
    fun g => mem_separableClosure_iff.mp (a ((R) g)).val.property,?_⟩
  intro g h
  have e := congrArg includeUnit (ha ((R) g) ((R) h))
  rw [ez,map_mul includeUnit,map_pow includeUnit,include_factor,← map_mul (R),(R).symm_apply_apply,(R).symm_apply_apply] at e
  have hν (g : Γ) : ν' ((R) g) = ν g := congrArg ν ((R).symm_apply_apply g)
  rw [hν,hν] at e
  have hunit : includeUnit (K:=K) (Units.map (algebraMap K (LocalClosure.Sep K)).toMonoidHom x) =
      Units.map (algebraMap K Ω).toMonoidHom x := by
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply K (LocalClosure.Sep K) Ω x.val).symm
  rw [e,mul_comm (_ / _) (f g),← mul_div_assoc (f g)]
  exact congrArg (fun u : Ωˣ => u ^ carry (ν g).toAdd (ν h).toAdd *
    (f g * action K Ω g (f h) / f (g*h))) hunit

#print axioms sep_cyclic
end GlobalProof.FF.Brauer
end
