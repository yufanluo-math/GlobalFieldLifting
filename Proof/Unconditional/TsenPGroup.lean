module

public import Unconditional.TsenPeriod

@[expose] public section


/-! Induction over a finite p-group, with all extensions of the
function field allowed as intermediate ground fields. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField Module NewProof.Temporary.PT GlobalProof.FF.Brauer
set_option Elab.async false
set_option maxRecDepth 9800
set_option maxHeartbeats 1550000

variable {F E : Type} [Field F] [Field E] [Algebra F E]
local notation "G" => Gal(E/F)

def AllSplit (F E : Type) [Field F] [Field E] [Algebra F E] : Prop :=
  ∀ z : Gal(E/F) → Gal(E/F) → Eˣ, Cocycle z → ∃ b, ∀ g h, z g h = factor b g h

theorem small (h : Nat.card G ≤ 1) [Finite G] : AllSplit F E := by
  haveI : Subsingleton G := by
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at h
    exact Fintype.card_le_one_iff_subsingleton.mp h
  intro z _
  refine ⟨fun _ => z 1 1,fun g t => ?_⟩
  rw [Subsingleton.elim g 1,Subsingleton.elim t 1,factor,one_smul,mul_div_cancel_right]

variable [FiniteDimensional F E]

theorem on_subgroup (H : Subgroup G) (hs : AllSplit (fixedField H) E)
    (z : G → G → Eˣ) (hz : Cocycle z) :
    ∃ b : G → Eˣ, ∀ g h, g ∈ H → h ∈ H → z g h = factor b g h := by
  classical
  let L := fixedField H
  let r : Gal(E/L) →* G := AlgEquiv.restrictScalarsHom F
  have hz' : Cocycle (fun g h : Gal(E/L) => z (r g) (r h)) := by
    intro g h t
    dsimp only
    rw [map_mul,map_mul]
    exact hz _ _ _
  obtain ⟨b,hb⟩ := hs _ hz'
  let e := subgroupEquivAlgEquiv H
  refine ⟨fun g => if hg : g ∈ H then b (e ⟨g,hg⟩) else 1,?_⟩
  intro g h hg hh
  rw [factor,dif_pos hg,dif_pos hh,dif_pos (H.mul_mem hg hh)]
  have t := hb (e ⟨g,hg⟩) (e ⟨h,hh⟩)
  rw [factor,← map_mul e] at t
  exact t

variable [IsGalois F E]

theorem one_step (C : Type) [Field C] [IsAlgClosed C] [Algebra C F] [IsFunctionField C F]
    {m : ℕ} [NeZero m] (ν : G →* Multiplicative (ZMod m))
    (hν : Function.Surjective ν) (hs : AllSplit (fixedField ν.ker) E) :
    AllSplit F E := by
  haveI : DiscreteTopology G := inferInstance
  intro z hz
  obtain ⟨b,hb⟩ := on_subgroup ν.ker hs z hz
  obtain ⟨x,a,_,ha⟩ := cyclic_galois ν (IsLocallyConstant.of_discrete _) hν z
    (IsLocallyConstant.of_discrete _) hz b (IsLocallyConstant.of_discrete _) hb
  obtain ⟨d,hd⟩ := split_period C ν hν x
  exact ⟨d*a,fun g h => by rw [ha,hd,factor_mul]⟩

theorem pgroup (C E : Type) [Field C] [Field E] [IsAlgClosed C] {p : ℕ} [Fact p.Prime]
    (d : ℕ) (F : Type) [Field F] [Algebra C F] [IsFunctionField C F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hp : IsPGroup p Gal(E/F)) (hd : Nat.card Gal(E/F) ≤ d) :
    AllSplit F E := by
  induction d generalizing F with
  | zero => exact small (hd.trans (Nat.zero_le 1))
  | succ d ih =>
    by_cases h : Nat.card Gal(E/F) ≤ 1
    · exact small h
    obtain ⟨ν,hν,hn⟩ := p_quotient hp (lt_of_not_ge h)
    apply one_step C ν hν
    let L := fixedField ν.ker
    letI : Algebra C L := ((algebraMap F L).comp (algebraMap C F)).toAlgebra
    haveI : IsScalarTower C F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsFunctionField C L := finite_extension C F L
    haveI : IsGalois L E := IsGalois.of_fixed_field E ν.ker
    let e := subgroupEquivAlgEquiv ν.ker
    have he : Nat.card Gal(E/L) = Nat.card ν.ker := (Nat.card_congr e.toEquiv).symm
    exact ih L ((hp.to_subgroup ν.ker).of_equiv e) (by rw [he]; omega)

#print axioms pgroup
end GlobalProof.FF.Tsen
end
