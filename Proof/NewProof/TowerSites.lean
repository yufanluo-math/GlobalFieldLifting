module

public import NewProof.TowerMap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Specialization of Proposition 6.2 to the actual decomposition
subgroups of an absolute number-field Galois group. -/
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


omit [DecidableEq (Local.Place K)] in
theorem change (M : Orientation K) : Change (M.sites Ω) := by
  intro b c he
  cases c <;> cases b
  case finite.finite v i z v' i' z' =>
    obtain rfl : v' = v := Sum.inl.inj he
    obtain ⟨x,rfl⟩ := exists_eq_comp_of_normal i i'
    refine ⟨x,?_⟩
    rintro _ ⟨u,rfl⟩
    refine ⟨u,?_⟩
    rw [show atFin (i.comp x.toAlgHom) u = x⁻¹*atFin i u*x from decompHom_comp i x u]
    simp [mul_assoc]
  case infinite.infinite w i w' i' =>
    obtain rfl : w' = w := Sum.inr.inj he
    obtain ⟨x,rfl⟩ := exists_eq_comp_of_normal i i'
    refine ⟨x,?_⟩
    rintro _ ⟨u,rfl⟩
    refine ⟨u,?_⟩
    rw [show atInf (i.comp x.toAlgHom) u = x⁻¹*atInf i u*x from decompHom_comp i x u]
    simp [mul_assoc]
  all_goals cases he

variable {F : Criterion (M.sites Ω) ι R}

omit [CharP (ResidueField S) p] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [Fact p.Prime] [DecidableEq (Local.Place K)] in
theorem high_support (hu : (M.sites Ω).Supported Sa A) :
    (M.sites Ω).Supported Sa (E.high A) :=
  fun b hb g hg => (congrArg (GeneralLinearGroup.map E.ext.toRingHom)
    (hu b hb g hg)).trans (map_one _)

omit [DecidableEq (Local.Place K)] in
theorem originals
    {W : Trunc.Base (M.sites Ω) (quotient (E.high A) p r) (E.high A)
      (external (E.high A) χ p r) p r h}
    (hi : IsAdic 𝔪) (ht : ∀ x, residue S (t x).val = x.val) (hχ : p ≠ 2 → χ = 1)
    (old : ∀ v ∈ W.init, ∃ b, (M.sites Ω).prime b = v ∧
      ∃ U : (M.sites Ω).decomp b →* GL ι S,
      LiftAt A (signedDet A t χ) ((M.sites Ω).decomp b).subtype U ∧
      ∀ C ∈ principal (ι:=ι) 𝔪 1, ∀ V : (M.sites Ω).decomp b →* GL ι R,
        (∀ g, V g = C * GeneralLinearGroup.map E.g (U g) * C⁻¹) → F b V)
    (aux : ∀ b, (M.sites Ω).prime b ∉ W.init → ∀ V, F b V) :
    Originals B W (E.values t) F := by
  refine ⟨E.values_det ht hχ (cycloDigits K Ω p r),?_,aux⟩
  intro v hv
  obtain ⟨b,rfl,U,hu,hF⟩ := old v hv
  exact ⟨_,rfl,_,E.integral hi hu (cycloDigits K Ω p r),hF⟩

#print axioms change
#print axioms originals
end NewProof.Number
end
