module

public import NewProof.TemporaryConeNormalize

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Comparison of compact H² with the continuous cone on the quotient

The signed local part of the degree-one differential descends along
with the global part. Thus normalization and inflation give an
equivalence modulo the actual image of this differential.
-/
noncomputable section
namespace NewProof.Temporary.PT.ByInertia
open Moving Inertia ContinuousCompactObstruction ContinuousRingLowDegree
set_option maxRecDepth 7000
variable {G P B Γ L Q M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Fintype L] [DecidableEq P] {X : Sites G P B} {t : L → B} {π : G →* Q}
    {m : ℕ} [AddCommGroup M] [Module (ZMod m) M] [TopologicalSpace M] [DiscreteTopology M]
    {σ : Q →* Γ} {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
    (H : ByInertia X (places X t) π) (lc : IsLocallyConstant σ)
local notation "A" => ZMod m
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod m) M := ⟨fun _ => continuous_of_discreteTopology⟩

local notation "Z" => ordinaryZ H ρ lc
local notation "D" => diff H ρ lc
local notation "C₂" => cycles₂ X (σ.comp π) ρ t
local notation "N₂" => boundaries₂ X (σ.comp π) ρ t

theorem normalizeInflate_boundary (z : Z) :
    normalizeInflate H (ρ:=ρ) lc z ∈ N₂ ↔ (D).range.mkQ z = 0 := by
  rw [← normalization_cl H lc z]
  let u := normalization H lc z
  change Exact X (σ.comp π) ρ t (fun x y => u.val.1 (π x,π y)) (fun i g => u.val.2 i g) ↔
    (D).range.mkQ u = 0
  constructor
  · rintro ⟨f,a,hf,sf,df,ef⟩
    obtain ⟨v,hv,ev⟩ := H.supported₁.mp ⟨hf,sf⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨(⟨v,hv.continuous⟩,a),Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply ContinuousMap.ext
      rintro ⟨b,d⟩
      obtain ⟨x,rfl⟩ := H.quotient.surjective b
      obtain ⟨y,rfl⟩ := H.quotient.surjective d
      change ρ (σ (π x)) (v (π y)) - v (π x*π y) + v (π x) = u.val.1 (π x,π y)
      simpa only [ev,map_mul,MonoidHom.comp_apply] using (df x y).symm
    · funext i
      apply ContinuousMap.ext
      intro g
      change -v (π g) - (ρ (σ (π g)) (a i) - a i) = u.val.2 i g
      simpa only [ev,MonoidHom.comp_apply] using (ef i g).symm
  · intro hu
    obtain ⟨⟨v,a⟩,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp hu
    have hs := H.supported₁.mpr
      (show ∃ d : Q → M, IsLocallyConstant d ∧ ∀ x : G, v (π x) = d (π x) from
        ⟨v,(IsLocallyConstant.iff_continuous _).mpr v.continuous,fun _ => rfl⟩)
    refine ⟨fun x => v (π x),a,hs.1,hs.2,?_,?_⟩
    · intro x y
      simp only [map_mul]
      exact congrArg (fun w : Z => w.val.1 (π x,π y)) he.symm
    · intro i g
      exact congrArg (fun w : Z => w.val.2 i g) he.symm

def compactEquiv : ordinaryH H ρ lc ≃ₗ[A] compactH2 X (σ.comp π) ρ t :=
  quotientEquiv (D).range N₂ (normalizeInflate H (ρ:=ρ) lc) (normalizeInflate_surjective H lc)
    (normalizeInflate_boundary H lc)

theorem compactEquiv_apply (z : Z) :
    compactEquiv H (ρ:=ρ) lc ((D).range.mkQ z) = (N₂).mkQ (normalizeInflate H (ρ:=ρ) lc z) := rfl

#print axioms normalizeInflate_boundary
#print axioms compactEquiv
#print axioms compactEquiv_apply
end NewProof.Temporary.PT.ByInertia
end
