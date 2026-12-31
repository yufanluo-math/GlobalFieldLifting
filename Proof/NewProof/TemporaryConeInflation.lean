module

public import NewProof.ConeClass
public import NewProof.TemporaryCompactH2
public import NewProof.TemporaryInflation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Normalizing the ordinary compact cone

We compare the continuous cone on the quotient with normalized
supported cochains. The value at (1,1) determines both degeneracies
of a global two-cocycle and the degeneracy of each local primitive.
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

omit [IsTopologicalGroup Q] in
theorem continuousAction (ρ : Γ →* (M ≃ₗ[A] M)) (lc : IsLocallyConstant σ) :
    Continuous (fun p : Q × M => ρ (σ p.1) p.2) := by
  have h₁ : IsLocallyConstant (fun p : Q × M => σ p.1) := lc.comp_continuous continuous_fst
  have h₂ : IsLocallyConstant (@Prod.snd Q M) :=
    (IsLocallyConstant.of_discrete (id : M → M)).comp_continuous continuous_snd
  exact (lc_pair h₁ h₂ (fun g x => ρ g x)).continuous

abbrev branch (X : Sites G P B) (t : L → B) (i : L) := ↥(X.decomp (t i))

abbrev placeMap (X : Sites G P B) (t : L → B) (π : G →* Q) (i : L) :
    branch X t i →* Q := π.comp (X.decomp (t i)).subtype

omit [IsTopologicalGroup Q] [IsTopologicalGroup G] in
theorem place_continuous (H : ByInertia X (places X t) π) (i : L) :
    Continuous (placeMap X t π i) :=
  H.quotient.continuous.comp continuous_subtype_val

abbrev ordinaryZ (H : ByInertia X (places X t) π) (ρ : Γ →* (M ≃ₗ[A] M))
    (lc : IsLocallyConstant σ) :=
  CompactZ2 A Q M L (branch X t) (placeMap X t π) H.place_continuous (ρ.comp σ)
    (continuousAction ρ lc)

abbrev ordinaryH (H : ByInertia X (places X t) π) (ρ : Γ →* (M ≃ₗ[A] M))
    (lc : IsLocallyConstant σ) :=
  ConeClass.H2c A Q M L (branch X t) (placeMap X t π) H.place_continuous (ρ.comp σ)
    (continuousAction ρ lc)

abbrev diff (H : ByInertia X (places X t) π) (ρ : Γ →* (M ≃ₗ[A] M))
    (lc : IsLocallyConstant σ) :=
  boundary A Q M L (branch X t) (placeMap X t π) H.place_continuous (ρ.comp σ)
    (continuousAction ρ lc)

local notation "Z" => ordinaryZ H ρ lc
local notation "D" => diff H ρ lc

theorem global_d (z : Z) (x y u : Q) :
    ρ (σ x) (z.val.1 (y,u)) - z.val.1 (x*y,u) + z.val.1 (x,y*u) - z.val.1 (x,y) = 0 :=
  DFunLike.congr_fun (congrArg Prod.fst (LinearMap.mem_ker.mp z.property)) (x,y,u)

theorem local_d (z : Z) (i : L) (g h : X.decomp (t i)) :
    ρ (σ (π g)) (z.val.2 i h) - z.val.2 i (g*h) + z.val.2 i g = -z.val.1 (π g,π h) := by
  have e := DFunLike.congr_fun (congrFun (congrArg Prod.snd
    (LinearMap.mem_ker.mp z.property)) i) (g,h)
  exact eq_neg_of_add_eq_zero_right e

theorem normalized (z : Z) (hz : z.val.1 (1,1) = 0) (x : Q) :
    z.val.1 (1,x) = 0 ∧ z.val.1 (x,1) = 0 := by
  constructor
  · simpa [hz] using
      global_d H lc z 1 1 x
  · have h := global_d H lc z x 1 1
    simp only [mul_one,hz,map_zero] at h
    rw [sub_add_cancel,zero_sub,neg_eq_zero] at h
    exact h

theorem normalized_local (z : Z) (hz : z.val.1 (1,1) = 0) (i : L) :
    z.val.2 i 1 = 0 := by
  simpa [hz] using local_d H lc z i 1 1

def normalization : Z →ₗ[A] Z where
  toFun z := z - D (ContinuousMap.const _ (z.val.1 (1,1)),0)
  map_add' := by
    intro z w
    have e : ((ContinuousMap.const Q ((z+w).val.1 (1,1)),0) : CompactOne Q M L) =
        (ContinuousMap.const Q (z.val.1 (1,1)),0) + (ContinuousMap.const Q (w.val.1 (1,1)),0) :=
      Prod.ext rfl (zero_add _).symm
    rw [e,map_add]
    abel
  map_smul' := by
    intro r z
    have e : ((ContinuousMap.const Q ((r • z).val.1 (1,1)),0) : CompactOne Q M L) =
        r • ((ContinuousMap.const Q (z.val.1 (1,1)),0) : CompactOne Q M L) :=
      Prod.ext rfl (smul_zero _).symm
    rw [e,map_smul,smul_sub]
    rfl

theorem normalization_zero (z : Z) : (normalization H lc z).val.1 (1,1) = 0 := by
  change z.val.1 (1,1) - (ρ (σ 1) (z.val.1 (1,1)) - z.val.1 (1,1) + z.val.1 (1,1)) = 0
  simp

theorem normalization_fixed (z : Z) (hz : z.val.1 (1,1) = 0) :
    normalization H lc z = z := by
  change z - D (ContinuousMap.const Q (z.val.1 (1,1)),0) = z
  rw [hz,show ((ContinuousMap.const Q 0,0) : CompactOne Q M L) = 0 from rfl,map_zero,sub_zero]

theorem normalization_cl (z : Z) :
    (D).range.mkQ (normalization H lc z) = (D).range.mkQ z := by
  change (D).range.mkQ (z - D _) = _
  have hd (x : CompactOne Q M L) : (D).range.mkQ (D x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  rw [map_sub,hd,sub_zero]

#print axioms normalization
#print axioms normalization_cl
end NewProof.Temporary.PT.ByInertia
end
