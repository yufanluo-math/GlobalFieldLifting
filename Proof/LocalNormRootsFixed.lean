module

public import GroundTheory.LocalFields.UnramifiedRootsOfUnity

@[expose] public section


/-! The local residue norm congruence forces roots of the specified
order to be fixed by every automorphism over the local field. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.LocalField ValuativeRel

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω]

theorem localNorm_roots_fixed {n : ℕ} (hnorm : n ∣ Nat.card 𝓀[K] - 1)
    (g : Gal(Ω/K)) (z : Ω) (hz : z ^ n = 1) : g z = z := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  let : NeZero (Nat.card 𝓀[K] - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_card_residueField_sub_one (L := K)
  let ξ : Ω := algebraMap K Ω (ζ : K)
  have hξ : IsPrimitiveRoot ξ (Nat.card 𝓀[K] - 1) := (hζ.map_of_injective
    (f := (𝒪[K]).subtype) Subtype.val_injective).map_of_injective
      (f := algebraMap K Ω) (algebraMap K Ω).injective
  obtain ⟨m, hm⟩ := hnorm
  have hz' : z ^ (Nat.card 𝓀[K] - 1) = 1 := by
    rw [hm, pow_mul, hz, one_pow]
  obtain ⟨i, _, hi⟩ := hξ.eq_pow_of_pow_eq_one hz'
  rw [← hi, map_pow]
  exact congrArg (fun x : Ω => x ^ i) (g.commutes (ζ : K))

#print axioms localNorm_roots_fixed

end LiftingAudit
