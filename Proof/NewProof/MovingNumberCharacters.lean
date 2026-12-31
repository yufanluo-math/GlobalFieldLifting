module

public import NewProof.MovingNumberPlaces

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Reduction of the actual cyclotomic character and the dyadic splitting condition. -/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}


def lowCharacter (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime] :
    Gal(Ω/K) →* (ZMod p)ˣ :=
  (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp (cyclotomic K Ω p)

def nu (p : ℕ) : (ZMod (p^2))ˣ →* (ZMod p)ˣ :=
  Units.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toMonoidHom

omit [NumberField K] [IsAlgClosure K Ω] in
theorem low_eq : lowCharacter K Ω p = (nu p).comp (cycloDigits K Ω p 2) := by
  apply DFunLike.ext
  intro g
  exact Units.ext (low_comp (p := p) (1 : Gal(Ω/K) →* GL Unit (ZMod p)) 2 (by decide) g).symm

theorem norm_low (req : ContainsRequired p Sa)
    (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ Sa) :
    (lowCharacter K Ω p ((M.sites Ω).φ b)).val = (placeNorm ((M.sites Ω).prime b) : ZMod p) := by
  change PadicInt.toZMod (cyclotomic K Ω p ((M.sites Ω).φ b)).val = _
  rw [M.cyclotomic_norm req b hb,map_natCast]

theorem norm_high (req : ContainsRequired p Sa) (r : ℕ)
    (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ Sa) :
    (cycloDigits K Ω p r ((M.sites Ω).φ b)).val =
      (placeNorm ((M.sites Ω).prime b) : ZMod (p^r)) := by
  change PadicInt.toZModPow r (cyclotomic K Ω p ((M.sites Ω).φ b)).val = _
  rw [M.cyclotomic_norm req b hb,map_natCast]

omit [NumberField K] [IsAlgClosure K Ω] in
theorem digits_ker {a r : ℕ} (h : a ≤ r) :
    (cycloDigits K Ω p r).ker ≤ (cycloDigits K Ω p a).ker := by
  intro g hg
  let u := (cyclotomic K Ω p g).val
  have hu : PadicInt.toZModPow r u = 1 :=
    congrArg Units.val (show cycloDigits K Ω p r g = 1 from hg)
  have hker (n : ℕ) : PadicInt.toZModPow n u = 1 ↔ (p : ℤ_[p])^n ∣ u - 1 := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,map_one,sub_eq_zero]
  apply Units.ext
  exact (hker a).mpr ((pow_dvd_pow _ h).trans ((hker r).mp hu))

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
  {A : Gal(Ω/K) →* GL ι k} {r : ℕ}

omit [NumberField K] [IsAlgClosure K Ω] in
theorem low_comp_eq (hr : 1 ≤ r) :
    (low A p r hr).comp (quotient A p r) = lowCharacter K Ω p :=
  DFunLike.ext _ _ fun g => Units.ext (low_comp A r hr g)

omit [NumberField K] [IsAlgClosure K Ω] in
theorem quotient_four (hr4 : p = 2 → 2 ≤ r) (hp : p = 2) :
    (quotient A p r).ker ≤ (cycloDigits K Ω p 2).ker := by
  rw [quotient_eq]
  exact inf_le_right.trans (digits_ker (hr4 hp))

theorem supported (hS : ContainsRequired p S) (sup : (M.sites Ω).Supported S A) :
    (M.sites Ω).Supported S (quotient A p r) := by
  intro b hb x hx
  have hu := M.cyclotomic_supported hS b hb x hx
  refine Subtype.ext (show joint A p r x = 1 from Prod.ext (sup b hb x hx) ?_)
  exact (congrArg (Units.map (PadicInt.toZModPow r).toMonoidHom) hu).trans (map_one _)

#print axioms low_eq
#print axioms digits_ker
end NewProof.Moving.Number
