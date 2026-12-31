module

public import NewProof.TemporaryConeInflation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Inflation from the ordinary compact cocycles

All normalized compact cocycles with the supportedness condition
occur. The representative chosen to descend them on the quotient
already has both degeneracies zero.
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

def normalizeInflate : Z →ₗ[A] C₂ where
  toFun z := by
    let u := normalization H lc z
    have hzero : u.val.1 (1,1) = 0 := normalization_zero H lc z
    have hs := H.supported₂.mpr
      (show ∃ d : Q → Q → M, IsLocallyConstant (Function.uncurry d) ∧ ∀ x y : G,
        u.val.1 (π x,π y) = d (π x) (π y) from
        ⟨fun x y => u.val.1 (x,y),(IsLocallyConstant.iff_continuous _).mpr
          u.val.1.continuous,fun _ _ => rfl⟩)
    refine ⟨(fun x y => u.val.1 (π x,π y),fun i g => u.val.2 i g),
      hs.1,hs.2,?_,fun i => (IsLocallyConstant.iff_continuous _).mpr
        (u.val.2 i).continuous,local_d H lc u,?_,normalized_local H lc u hzero⟩
    · intro x y v
      change ρ (σ (π x)) (u.val.1 (π y,π v)) - u.val.1 (π (x*y),π v) +
        u.val.1 (π x,π (y*v)) - u.val.1 (π x,π y) = 0
      rw [map_mul,map_mul]
      exact global_d H lc u _ _ _
    · intro x
      change u.val.1 (π 1,π x) = 0 ∧ u.val.1 (π x,π 1) = 0
      rw [map_one]
      exact normalized H lc u hzero _
  map_add' := by
    intro z w
    apply Subtype.ext
    change (fun x y => (normalization H lc (z+w)).val.1 (π x,π y),
      fun i g => (normalization H lc (z+w)).val.2 i g) = _
    rw [map_add]
    rfl
  map_smul' := by
    intro r z
    apply Subtype.ext
    change (fun x y => (normalization H lc (r • z)).val.1 (π x,π y),
      fun i g => (normalization H lc (r • z)).val.2 i g) = _
    rw [map_smul]
    rfl

theorem normalizeInflate_surjective : Function.Surjective (normalizeInflate H (ρ:=ρ) lc) := by
  intro z
  have hz : Cone X (σ.comp π) ρ t z.val.1 z.val.2 := z.property
  obtain ⟨c,hc,e⟩ := H.supported₂.mp ⟨hz.lc,hz.support⟩
  let w : CompactTwo Q M L (branch X t) :=
    (⟨Function.uncurry c,hc.continuous⟩,fun i => ⟨z.val.2 i,(hz.local_lc i).continuous⟩)
  have hw : w ∈ Z := by
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · apply ContinuousMap.ext
      rintro ⟨a,b,d⟩
      obtain ⟨x,rfl⟩ := H.quotient.surjective a
      obtain ⟨y,rfl⟩ := H.quotient.surjective b
      obtain ⟨v,rfl⟩ := H.quotient.surjective d
      change ρ (σ (π x)) (c (π y) (π v)) - c (π x*π y) (π v) +
        c (π x) (π y*π v) - c (π x) (π y) = 0
      simpa only [e,map_mul,MonoidHom.comp_apply] using hz.dc x y v
    · funext i
      apply ContinuousMap.ext
      rintro ⟨g,h⟩
      change c (π g) (π h) +
        (ρ ((σ.comp π) g) (z.val.2 i h) - z.val.2 i (g*h) + z.val.2 i g) = 0
      rw [hz.db i g h,e,add_neg_cancel]
  let u : Z := ⟨w,hw⟩
  have hzero : u.val.1 (1,1) = 0 := by
    change c 1 1 = 0
    simpa only [e,map_one] using (hz.normalized 1).1
  refine ⟨u,Subtype.ext ?_⟩
  change (fun x y => (normalization H lc u).val.1 (π x,π y),
    fun i g => (normalization H lc u).val.2 i g) = z.val
  rw [normalization_fixed H lc u hzero]
  exact Prod.ext (funext fun x => funext fun y => (e x y).symm) rfl

#print axioms normalizeInflate
#print axioms normalizeInflate_surjective
end NewProof.Temporary.PT.ByInertia
end
