module

public import MarkedToralUnramifiedPowers433
public import MarkedToralAbsoluteWildFactor433
public import GroundTheory.LocalFields.MaximalUnramified

@[expose] public section


/-! On the genuine wild-inertia quotient the original arithmetic Frobenius
supplies a section. A prescribed generator of tame inertia gives a dense
cyclic subgroup of the kernel of this quotient's unramified degree. -/
noncomputable section
namespace LiftingAudit
open GroundTheory.ProfCoh GroundTheory.LocalField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
open ValuativeRel
set_option Elab.async false
set_option maxHeartbeats 1150000
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
local notation "G" => Gal(Ω / K)
local notation "W" => wildInertiaGroup K Ω
local notation "T" => G ⧸ W
local notation "q" => QuotientGroup.mk' W
local notation "B" => Multiplicative ℤ̂
local notation "b" => Multiplicative.ofAdd (1 : ℤ̂)

omit [IsSepClosure K Ω] in
theorem markedToral_originalWildLeInertia433 : W ≤ inertiaGroup K Ω :=
  IntermediateField.fixingSubgroup_antitone (maximalUnramifiedExtension_le_tameExtension K Ω)

def markedToralTameDegree433 : T →* B :=
  QuotientGroup.lift W (unramifiedDegree K Ω) (by
    intro g hg
    apply MonoidHom.mem_ker.mp
    rw [ker_unramifiedDegree]
    exact markedToral_originalWildLeInertia433 hg)

local notation "deg" => markedToralTameDegree433 (K := K) (Ω := Ω)

theorem markedToral_tameDegreeContinuous433 : Continuous deg :=
  (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr continuous_unramifiedDegree

/-- The source meaning of the chosen tame inertia generator, expressed on
the quotient of the original absolute Galois group by actual wild inertia. -/
def MarkedToralOriginalTameGenerator433 (τ : G) : Prop :=
  ∀ g : G, g∈inertiaGroup K Ω → q g ∈ closure (Set.range (fun n : ℤ => (q τ)^n))

theorem markedToral_originalTameMarks433 (φ τ : G) (hφ : unramifiedDegree K Ω φ=b)
    (hτ : τ∈inertiaGroup K Ω) (hgen : MarkedToralOriginalTameGenerator433 τ) :
    ∃ (s : B →* T) (t : (deg).ker), Continuous s ∧ Function.RightInverse s deg ∧
      s b=q φ ∧ t.val=q τ ∧ DenseRange (fun n : ℤ => t^n) := by
  obtain ⟨s₀,cs₀,hs₀,r₀⟩ := NativeProcyclicSection.exists_section (unramifiedDegree K Ω)
    continuous_unramifiedDegree b markedToral_unramifiedGenerator433 φ hφ
  let s := (q).comp s₀
  have hτ₀ : unramifiedDegree K Ω τ=1 := by
    apply MonoidHom.mem_ker.mp
    rw [ker_unramifiedDegree]
    exact hτ
  let t : (deg).ker := ⟨q τ,hτ₀⟩
  refine ⟨s,t,QuotientGroup.continuous_mk.comp cs₀,r₀,congrArg q hs₀,rfl,?_⟩
  intro x
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective W x.val
  have hgi : g∈inertiaGroup K Ω := by
    change g∈(maximalUnramifiedExtension K Ω).fixingSubgroup
    rw [← ker_unramifiedDegree]
    change deg (q g)=1
    exact hg ▸ x.property
  change x∈closure (Set.range (fun n : ℤ => t^n))
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have im : Subtype.val '' Set.range (fun n : ℤ => t^n) = Set.range (fun n : ℤ => (q τ)^n) := by
    rw [← Set.range_comp]
    rfl
  change x.val∈closure (Subtype.val '' Set.range (fun n : ℤ => t^n))
  rw [im,←hg]
  exact hgen g hgi

#print axioms markedToral_originalWildLeInertia433
#print axioms markedToral_tameDegreeContinuous433
#print axioms markedToral_originalTameMarks433
end LiftingAudit
