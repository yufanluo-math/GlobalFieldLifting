module

public import GlobalProof.InitBase
public import NewProof.TowerMap

@[expose] public section


/-!
# The initial representation over a single truncated coefficient ring
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Graded NewProof.Local NewProof.Bootstrap NewProof.Mixed IsLocalRing GroundTheory.ProfCoh
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
variable {p r h : ℕ} [Fact p.Prime] {ι R S : Type} [Fintype ι] [DecidableEq ι]
    {M : Frame K} {Sa : Finset (FinPrime K)}

open NewProof.Tower
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
    [CommRing S] [IsLocalRing S] [TopologicalSpace S] {π : R}
    [Finite (ResidueField R)] [CharP (ResidueField R) p] [CharP (ResidueField S) p]
    {B : Parameters R π p r h} {A : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField S)}
    {t : (ResidueField S)ˣ →* Sˣ} {χ : Gal(AlgebraicClosure K/K) →* ℤˣ}
    [DecidableEq (FinPrime K)] (E : DeepMap B S)
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R

variable {F : Criterion M.sites ι R}

omit [CharP (ResidueField S) p] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [Fact p.Prime] [DecidableEq (FinPrime K)] in
theorem high_support (hu : M.sites.Supported Sa A) :
    M.sites.Supported Sa (E.high A) :=
  fun b hb g hg => (congrArg (GeneralLinearGroup.map E.ext.toRingHom)
    (hu b hb g hg)).trans (map_one _)

omit [DecidableEq (FinPrime K)] in
theorem originals
    {W : Trunc.Base M.sites (quotient (E.high A) p r) (E.high A)
      (external (E.high A) χ p r) p r h}
    (hi : IsAdic 𝔪) (ht : ∀ x, residue S (t x).val = x.val) (hχ : p ≠ 2 → χ = 1)
    (old : ∀ v ∈ W.init, ∃ b, M.sites.prime b = v ∧
      ∃ U : M.sites.decomp b →* GL ι S,
      LiftAt A (signedDet A t χ) (M.sites.decomp b).subtype U ∧
      ∀ C ∈ principal (ι:=ι) 𝔪 1, ∀ V : M.sites.decomp b →* GL ι R,
        (∀ g, V g = C * GeneralLinearGroup.map E.g (U g) * C⁻¹) → F b V)
    (aux : ∀ b, M.sites.prime b ∉ W.init → ∀ V, F b V) :
    Originals B W (E.values t) F := by
  refine ⟨E.values_det ht hχ (cycloDigits K Ω p r),?_,aux⟩
  intro v hv
  obtain ⟨b,rfl,U,hu,hF⟩ := old v hv
  exact ⟨_,rfl,_,E.integral hi hu (cycloDigits K Ω p r),hF⟩

variable [IsAdicComplete (maximalIdeal R) R]
    [∀ m : ℕ, Finite (trunc (maximalIdeal R) m)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)]

theorem function_anchor
    (c : Cross K p) (tr : Transitive K)
    (ha : IsLocallyConstant A) (hc : IsLocallyConstant χ)
    (hA : M.sites.Supported Sa A) (hr : M.sites.Supported Sa χ)
    (hi : IsAdic 𝔪) (ht : ∀ x, residue S (t x).val = x.val) (hχ : p ≠ 2 → χ = 1)
    (old : ∀ v ∈ Sa, ∃ b, M.sites.prime b = v ∧
      ∃ U : M.sites.decomp b →* GL ι S,
      LiftAt A (signedDet A t χ) (M.sites.decomp b).subtype U ∧
      ∀ C ∈ principal (ι:=ι) 𝔪 1, ∀ V : M.sites.decomp b →* GL ι R,
        (∀ g, V g = C * GeneralLinearGroup.map E.g (U g) * C⁻¹) → F b V)
    (aux : ∀ b, M.sites.prime b ∉ Sa → ∀ V, F b V)
    (ar : ∀ W : Trunc.Base M.sites (quotient (E.high A) p r) (E.high A)
      (external (E.high A) χ p r) p r h, W.init = Sa → Nonempty (Trunc.Sources W))
    (f : ℤ_[p] →+* R) (i₀ : ι) :
    ∃ (S₀ : Finset (FinPrime K)) (δ : Gal(AlgebraicClosure K/K) →* Rˣ)
      (P₀ : Gal(AlgebraicClosure K/K) →* GL ι (trunc 𝔪 h)) (mark : ι → GlobalProof.FF.Branch K),
      Finite δ.range ∧
      Nonempty (Anchor M.sites Sa S₀ p π B.ht (E.high A) δ P₀ mark B.zeta F) := by
  have hr' : 1 ≤ r := le_trans (by decide : 1 ≤ 3) B.exponent
  have ca : IsLocallyConstant (E.high A) := ha.comp (GeneralLinearGroup.map E.ext.toRingHom)
  let W := initBase c ca hc (high_support E hA) hr B.ht hr' B.cap
  have init := originals E (W:=W) (F:=F) hi ht hχ old aux
  obtain ⟨Z⟩ := ar W rfl
  let : Fintype (jointGroup (E.high A) p r) := Fintype.ofFinite _
  let : CompactSpace Gal(Ω/K) := ag_compact K
  exact bootstrap B (E.values t) Z init f (M.changeBranch tr) i₀

#print axioms function_anchor
end GlobalProof.FF
end
