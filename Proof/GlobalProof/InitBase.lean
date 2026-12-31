module

public import GlobalProof.PrimeData
public import NewProof.LocalBase

@[expose] public section


/-!
# The joint quotient and the external determinant in §6
-/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Local Matrix IsLocalRing
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
variable {p : ℕ} [Fact p.Prime] {R ι : Type} [CommRing R] [IsLocalRing R]
  [Fintype ι] [DecidableEq ι]

variable {M : Frame K} {S : Finset (FinPrime K)}
  {A : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField R)} {χ : Gal(AlgebraicClosure K/K) →* ℤˣ}

theorem external_supported (c : Cross K p) (hA : M.sites.Supported S A)
    (hχ : M.sites.Supported S χ) (r : ℕ) :
    M.sites.Supported S (external A χ p r) := by
  intro b hb x hx
  have hu := M.cyclotomic_supported c S b hb x hx
  exact Prod.ext (detSource_supported hA hχ b hb x hx)
    ((congrArg (Units.map (PadicInt.toZModPow r).toMonoidHom) hu).trans (map_one _))

variable [DecidableEq (FinPrime K)] [CharP (ResidueField R) p]

def initBase (c : Cross K p)
    (ha : IsLocallyConstant A) (hc : IsLocallyConstant χ)
    (hA : M.sites.Supported S A) (hχ : M.sites.Supported S χ)
    {h r : ℕ} (hh : 2 ≤ h) (hr : 1 ≤ r) (hcap : h ≤ p^r) :
    Trunc.Base M.sites (quotient A p r) A (external A χ p r) p r h where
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
  ext_ram := external_supported c hA hχ r
  frame := fun v _ => M.cover v
  norm := norm
  tame := fun b _ => M.primeData b c
  unity := by
    intro b _ hsplit
    apply M.unity c r b
    exact congrArg Prod.snd (show external A χ p r (M.sites.φ b) = 1 from
      (hsplit (M.sites.φmem b)).2)


#print axioms initBase
end GlobalProof.FF
end
