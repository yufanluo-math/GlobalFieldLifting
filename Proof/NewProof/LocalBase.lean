module

public import NewProof.LocalPrimeData
public import NewProof.LocalCatalog
public import NewProof.LocalCyclotomic
public import NewProof.TruncState

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The residual and cyclotomic quotient and the external determinant
coordinate in §6.2. All supports, norm values and tame presentations are
attached to the actual absolute Galois group and finite places. -/
noncomputable section
namespace NewProof.Local
open NumberField Matrix IsLocalRing
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R ι k : Type} [CommRing R] [IsLocalRing R]
  [Fintype ι] [DecidableEq ι] [Field k]

abbrev joint (A : Gal(Ω/K) →* GL ι k) (p r : ℕ) [Fact p.Prime] :=
  A.prod (cycloDigits K Ω p r)

abbrev jointGroup (A : Gal(Ω/K) →* GL ι k) (p r : ℕ) [Fact p.Prime] :=
  (joint A p r).range

abbrev quotient (A : Gal(Ω/K) →* GL ι k) (p r : ℕ) [Fact p.Prime] :=
  (joint A p r).rangeRestrict

abbrev high (A : Gal(Ω/K) →* GL ι k) (p r : ℕ) [Fact p.Prime] :
    jointGroup A p r →* (ZMod (p^r))ˣ :=
  (MonoidHom.snd _ _).comp (jointGroup A p r).subtype

abbrev low (A : Gal(Ω/K) →* GL ι k) (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    jointGroup A p r →* (ZMod p)ˣ :=
  (Units.map (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hr)) (ZMod p)).toMonoidHom).comp (high A p r)

abbrev external (A : Gal(Ω/K) →* GL ι (ResidueField R)) (χ : Gal(Ω/K) →* ℤˣ)
    (p r : ℕ) [Fact p.Prime] := (detSource A χ).prod (cycloDigits K Ω p r)

omit [NumberField K] [IsAlgClosure K Ω] in
theorem quotient_lc {A : Gal(Ω/K) →* GL ι k} (ha : IsLocallyConstant A) (r : ℕ) :
    IsLocallyConstant (quotient A p r) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(ha.prodMk (cyclo_lc (p := p) r)).eventually_eq g] with x hx
  exact Subtype.ext hx

omit [NumberField K] [IsAlgClosure K Ω] in
theorem quotient_eq {A : Gal(Ω/K) →* GL ι k} (r : ℕ) :
    (quotient A p r).ker = A.ker ⊓ (cycloDigits K Ω p r).ker := by
  apply SetLike.ext
  intro g
  constructor
  · intro h
    have he : joint A p r g = 1 := congrArg Subtype.val (show quotient A p r g = 1 from h)
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · intro h
    exact Subtype.ext (show joint A p r g = 1 from Prod.ext h.1 h.2)

omit [NumberField K] [IsAlgClosure K Ω] in
theorem high_comp (A : Gal(Ω/K) →* GL ι k) (r : ℕ) :
    (high A p r).comp (quotient A p r) = cycloDigits K Ω p r := rfl

omit [NumberField K] [IsAlgClosure K Ω] in
theorem low_comp (A : Gal(Ω/K) →* GL ι k) (r : ℕ) (hr : 1 ≤ r) (g : Gal(Ω/K)) :
    (low A p r hr (quotient A p r g)).val =
      PadicInt.toZMod (cyclotomic K Ω p g).val := by
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hr)) (ZMod p)
  change f (PadicInt.toZModPow r (cyclotomic K Ω p g).val) = _
  let x := (cyclotomic K Ω p g).val
  let a := (PadicInt.toZModPow r x).val
  have hx : x - (a : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow r) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hx
  obtain ⟨y,hy⟩ := (dvd_pow_self (p:ℤ_[p]) (Nat.ne_zero_of_lt hr)).trans hx
  have ht := congrArg (PadicInt.toZMod (p:=p)) hy
  rw [map_sub,map_mul,map_natCast,map_natCast,ZMod.natCast_self,zero_mul,sub_eq_zero] at ht
  exact (ZMod.cast_eq_val _).trans ht.symm

namespace Orientation
variable {M : Orientation K} {S : Finset (Place K)}
  {A : Gal(Ω/K) →* GL ι (ResidueField R)} {χ : Gal(Ω/K) →* ℤˣ}

theorem external_supported (hS : ContainsRequired p S) (hA : (M.sites Ω).Supported S A)
    (hχ : (M.sites Ω).Supported S χ) (r : ℕ) :
    (M.sites Ω).Supported S (external A χ p r) := by
  intro b hb x hx
  have hu := M.cyclotomic_supported hS b hb x hx
  exact Prod.ext (detSource_supported hA hχ b hb x hx)
    ((congrArg (Units.map (PadicInt.toZModPow r).toMonoidHom) hu).trans (map_one _))

theorem quotient_supported (hS : ContainsRequired p S) (hA : (M.sites Ω).Supported S A) (r : ℕ) :
    (M.sites Ω).Supported S (quotient A p r) := by
  intro b hb x hx
  have hu := M.cyclotomic_supported hS b hb x hx
  refine Subtype.ext (show joint A p r x = 1 from Prod.ext (hA b hb x hx) ?_)
  exact (congrArg (Units.map (PadicInt.toZModPow r).toMonoidHom) hu).trans (map_one _)

variable [DecidableEq (Place K)] [CharP (ResidueField R) p]

def base (D : Presentations M p) (hS : ContainsRequired p S)
    (ha : IsLocallyConstant A) (hc : IsLocallyConstant χ)
    (hA : (M.sites Ω).Supported S A) (hχ : (M.sites Ω).Supported S χ)
    {h r : ℕ} (hh : 2 ≤ h) (hr : 1 ≤ r) (hcap : h ≤ p^r) :
    Trunc.Base (M.sites Ω) (quotient A p r) A (external A χ p r) p r h where
  init := S
  two := hh
  cap := hcap
  pos := hr
  surj := (joint A p r).rangeRestrict_surjective
  small := by
    rw [quotient_eq]
    intro g hg
    exact ⟨hg.1,congrArg Prod.snd (show external A χ p r g = 1 from hg.2)⟩
  large := by rw [quotient_eq]; exact inf_le_left
  residual := ha
  ext := (detSource_locallyConstant ha hc).prodMk (cyclo_lc r)
  ram := hA
  ext_ram := external_supported hS hA hχ r
  frame := fun v _ => M.cover v
  norm := placeNorm
  tame := primeData D hS
  unity := by
    intro b hb hsplit
    apply M.unity hS r b hb
    exact congrArg Prod.snd (show external A χ p r ((M.sites Ω).φ b) = 1 from
      (hsplit ((M.sites Ω).φmem b)).2)

end Orientation
#print axioms Orientation.base
end NewProof.Local
