module

public import NewProof.LocalBase
public import NewProof.GradedRegularLow

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The cyclotomic coordinates for §§8–9 come from the same full
cyclotomic character. Reduction at depth at least 3e determines the
character modulo p², including when p=2. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open NumberField
open IsDiscreteValuationRing (addVal)
open scoped Padic Classical
set_option maxRecDepth 6300
set_option maxHeartbeats 3000000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p e s m N : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} {M : Orientation K} {Sa : Finset (Local.Place K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(Ω/K)
local notation "η" => cycloDigits K Ω p 2

def wide (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (m : ℕ) (f : ℤ_[p] →+* R) :
    Gal(Ω/K) →* (Graded.trunc 𝔪 m)ˣ :=
  (Units.map ((proj 𝔪 m).comp f).toMonoidHom).comp (cyclotomic K Ω p)

variable (f : ℤ_[p] →+* R)

omit [NumberField K] [IsAlgClosure K Ω] in
theorem wide_lc (hp : (p:R) ∈ 𝔪) : IsLocallyConstant (wide K Ω m f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(cyclo_lc (K:=K) (Ω:=Ω) (p:=p) m).eventually_eq g] with y hy
  apply Units.ext
  let x := (cyclotomic K Ω p y).val - (cyclotomic K Ω p g).val
  have h : x ∈ RingHom.ker (PadicInt.toZModPow m) :=
    RingHom.mem_ker.mpr (by dsimp only [x]; rw [map_sub]; exact sub_eq_zero.mpr (congrArg Units.val hy))
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  apply Ideal.Quotient.eq.mpr
  change f (cyclotomic K Ω p y).val - f (cyclotomic K Ω p g).val ∈ 𝔪^m
  rw [← map_sub]
  have hm := map_dvd f h
  rw [map_pow,map_natCast] at hm
  exact Ideal.mem_of_dvd _ hm (Ideal.pow_mem_pow hp _)

omit [NumberField K] [IsAlgClosure K Ω] in
theorem wide_ker (hp : Irreducible π) (he : 0 < e) (ram : addVal R (p:R) = e)
    (hm : 3*e ≤ m) : (wide K Ω m f).ker ≤ (η).ker := by
  intro g hg
  let x := (cyclotomic K Ω p g).val - 1
  have hz : proj 𝔪 m (f x) = 0 := by
    dsimp only [x]
    rw [map_sub,map_one,map_sub,map_one,sub_eq_zero]
    exact congrArg Units.val (MonoidHom.mem_ker.mp hg)
  have h : f x ∈ 𝔪 ^ (e*3) :=
    Ideal.pow_le_pow_right (show e*3 ≤ m by omega) (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [hp.maximalIdeal_eq,valuation_mem hp] at h
  have h' := padic_cube_divides_of_image_depth f he (by rwa [map_natCast]) x h
  have hm' : x ∈ RingHom.ker (PadicInt.toZModPow 2) := by
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (by decide : 2 ≤ 3)).trans h'
  rw [RingHom.mem_ker] at hm'
  dsimp only [x] at hm'
  rw [map_sub,map_one,sub_eq_zero] at hm'
  apply MonoidHom.mem_ker.mpr
  exact Units.ext hm'

theorem wide_frob (hs : ContainsRequired p Sa) (b : Branch K Ω)
    (hb : (M.sites Ω).prime b ∉ Sa) :
    (wide K Ω m f ((M.sites Ω).φ b)).val = proj 𝔪 m (placeNorm ((M.sites Ω).prime b):R) := by
  change proj 𝔪 m (f (cyclotomic K Ω p ((M.sites Ω).φ b)).val) = _
  rw [M.cyclotomic_norm hs b hb,map_natCast]

theorem small_frob (hs : ContainsRequired p Sa) (b : Branch K Ω)
    (hb : (M.sites Ω).prime b ∉ Sa) (he : η ((M.sites Ω).φ b) = 1) :
    (placeNorm ((M.sites Ω).prime b) : ZMod (p^2)) = 1 := by
  have h : PadicInt.toZModPow 2 (cyclotomic K Ω p ((M.sites Ω).φ b)).val = 1 := congrArg Units.val he
  rwa [M.cyclotomic_norm hs b hb,map_natCast] at h

#print axioms wide_lc
#print axioms wide_ker
end NewProof.Number
end
