module

public import NewProof.MovingNumberBrauer
public import NewProof.MovingNumberArithmetic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Geometry and scalar ramification away from the places above p and infinity. -/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}


open Inertia

omit [Fact p.Prime] in
theorem away (req : ContainsRequired p Sa) : Away (M.sites Ω) Sa where
  compact := by
    rintro (⟨v,i,z⟩|⟨w,j⟩) out
    · let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
      exact Function.Surjective.compactSpace (M.continuous_finiteEquiv v i z)
        (M.finiteEquiv v i z).surjective
    · exact (out (req.2 w)).elim
  free := M.free Sa req.2
  normal := by
    rintro (⟨v,i,z⟩|⟨w,j⟩) out
    · intro a ha x
      let e := M.finiteEquiv v i z
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨x,rfl⟩ := e.surjective x
      have a' := (M.finiteEquiv_inertia v i z a).mp ha
      rw [← map_inv,← map_mul,← map_mul]
      apply (M.finiteEquiv_inertia v i z _).mpr
      rw [finInertia,MonoidHom.mem_ker,map_mul,map_mul,map_inv,
        show finDegree v a = 1 from a',mul_one,inv_mul_cancel]
    · exact (out (req.2 w)).elim

omit [NumberField K] [IsAlgClosure K Ω] in
theorem lc_low : IsLocallyConstant (lowCharacter K Ω p) := by
  rw [low_eq]
  exact (cyclo_lc (p := p) 2).comp (nu p)

theorem supported_high (req : ContainsRequired p Sa) (r : ℕ) :
    (M.sites Ω).Supported Sa (cycloDigits K Ω p r) := by
  intro b hb x hx
  exact (congrArg (Units.map (PadicInt.toZModPow r).toMonoidHom)
    (M.cyclotomic_supported req b hb x hx)).trans (map_one _)

theorem supported_low (req : ContainsRequired p Sa) :
    (M.sites Ω).Supported Sa (lowCharacter K Ω p) := by
  rw [low_eq]
  intro b hb x hx
  rw [MonoidHom.comp_apply,supported_high req 2 b hb x hx,map_one]

#print axioms away
end NewProof.Moving.Number
