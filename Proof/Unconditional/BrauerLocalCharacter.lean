module

public import Unconditional.BrauerCharacterLift
public import Unconditional.BrauerTranslated

@[expose] public section


/-! Extend the normalized scalar invariant from local two-cocycles to
all scalar two-cochains as an additive character. The extension is only
evaluated on cochains in the proof of descent. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Temporary.PT GlobalProof.FF.Normalize
set_option Elab.async false
set_option maxHeartbeats 980000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 120000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
include c

theorem local_character (a : Point K) (f : Γ) (j : ℕ) :
    ∃ t : (D a → D a → ZMod (p^j)) →+ RationalCircle,
      (∀ z, IsLocallyConstant (Function.uncurry z) →
        Closed ((digits j ε).comp (D a).subtype) z →
        t z = Normalize.trace L r (invariants L) a f (fun g h => embed (p^j) (z g h))) ∧
      (∀ z, IsLocallyConstant (Function.uncurry z) →
        Closed ((digits j ε).comp (D a).subtype) z →
        Coboundary ((digits j ε).comp (D a).subtype) z → t z = 0) := by
  let M := L a
  let C := M.comparison
  let r' := translatedRoots r f
  let ω := (NewProof.Local.cycloDigits K (AlgebraicClosure K) p j).comp (D a).subtype
  letI : NeZero ((p^j : ℕ) : M.E) := ⟨Normalize.sep_ne C c j⟩
  obtain ⟨ζ,hζ,_⟩ := C.local_root (Normalize.residue_ne C c j) (r'.primitive j).pow_eq_one
  let u := Normalize.localRoot C r' c hζ.symm
  let b : scalarCycles ω →+ RationalCircle := (invariants L a).comp u.cochainClass
  let i := (scalarCycles ω).subtype.toAddMonoidHom
  obtain ⟨t,ht⟩ := character_lift i b (by
    intro z hz
    rw [show z = 0 from Subtype.ext hz]
    exact map_zero b)
  refine ⟨t,?_,?_⟩
  · intro z hz he
    let x : scalarCycles ω := ⟨z,hz,he⟩
    rw [← translated_trace]
    refine (ht x).trans ?_
    change invariants L a (brauerRead M.F M.E (u.toUnits x)) =
      traceAt C r' (invariants L a) 1 (fun g h => embed (p^j) (z g h))
    rw [trace_embed C c r' hζ.symm]
    simp only [inv_one,map_one,Units.val_one,one_mul]
    rfl
  · intro z hz he hb
    let x : scalarCycles ω := ⟨z,hz,he⟩
    refine (ht x).trans ?_
    change invariants L a (brauerRead M.F M.E (u.toUnits x)) = 0
    rw [(u.zero_iff x).mpr hb,map_zero]

#print axioms local_character
end GlobalProof.FF.Brauer
end
