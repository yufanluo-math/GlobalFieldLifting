module

public import NewProof.TowerSites

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The representation at the end of §6, over the intended global
Galois group. The low-level lifts on the original decomposition groups
supply all old constraints. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Graded NewProof.Local NewProof.Bootstrap NewProof.Mixed IsLocalRing
open NumberField GroundTheory.ProfCoh
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p r h : ℕ} [Fact p.Prime] {ι R S : Type} [Fintype ι] [DecidableEq ι]
    {M : Orientation K} {Sa : Finset (Local.Place K)}

open NewProof.Tower
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
    [CommRing S] [IsLocalRing S] [TopologicalSpace S] {π : R}
    [Finite (ResidueField R)] [CharP (ResidueField R) p] [CharP (ResidueField S) p]
    {B : Parameters R π p r h} {A : Gal(Ω/K) →* GL ι (ResidueField S)}
    {t : (ResidueField S)ˣ →* Sˣ} {χ : Gal(Ω/K) →* ℤˣ}
    [DecidableEq (Local.Place K)] (E : DeepMap B S)
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R

variable [IsAdicComplete (maximalIdeal R) R]
    [∀ m : ℕ, Finite (trunc (maximalIdeal R) m)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {F : Criterion (M.sites Ω) ι R}

theorem number_anchor
    (D : M.Presentations p) (hS : ContainsRequired p Sa)
    (ha : IsLocallyConstant A) (hc : IsLocallyConstant χ)
    (hA : (M.sites Ω).Supported Sa A) (hr : (M.sites Ω).Supported Sa χ)
    (hi : IsAdic 𝔪) (ht : ∀ x, residue S (t x).val = x.val) (hχ : p ≠ 2 → χ = 1)
    (old : ∀ v ∈ Sa, ∃ b, (M.sites Ω).prime b = v ∧
      ∃ U : (M.sites Ω).decomp b →* GL ι S,
      LiftAt A (signedDet A t χ) ((M.sites Ω).decomp b).subtype U ∧
      ∀ C ∈ principal (ι:=ι) 𝔪 1, ∀ V : (M.sites Ω).decomp b →* GL ι R,
        (∀ g, V g = C * GeneralLinearGroup.map E.g (U g) * C⁻¹) → F b V)
    (aux : ∀ b, (M.sites Ω).prime b ∉ Sa → ∀ V, F b V)
    (ar : ∀ W : Trunc.Base (M.sites Ω) (quotient (E.high A) p r) (E.high A)
      (external (E.high A) χ p r) p r h, W.init = Sa → Nonempty (Trunc.Sources W))
    (f : ℤ_[p] →+* R) (i₀ : ι) :
    ∃ (S₀ : Finset (Local.Place K)) (δ : Gal(Ω/K) →* Rˣ)
      (P₀ : Gal(Ω/K) →* GL ι (trunc 𝔪 h)) (mark : ι → Branch K Ω),
      Finite δ.range ∧
      Nonempty (Anchor (M.sites Ω) Sa S₀ p π B.ht (E.high A) δ P₀ mark B.zeta F) := by
  have hr' : 1 ≤ r := le_trans (by decide : 1 ≤ 3) B.exponent
  have ca : IsLocallyConstant (E.high A) := ha.comp (GeneralLinearGroup.map E.ext.toRingHom)
  let W := Orientation.base D hS ca hc (high_support E hA) hr B.ht hr' B.cap
  have init := originals E (W:=W) (F:=F) hi ht hχ old aux
  obtain ⟨Z⟩ := ar W rfl
  let : Fintype (jointGroup (E.high A) p r) := Fintype.ofFinite _
  exact bootstrap B (E.values t) Z init f (change M) i₀

#print axioms number_anchor
end NewProof.Number
end
