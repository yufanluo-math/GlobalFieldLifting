module

public import NewProof.TemporaryConeEquiv
public import NewProof.TemporaryClassTrace

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact Poitou–Tate in terms of the Pontryagin transpose

Here both cohomology groups use the quotient by outside inertia.
We construct the transpose of the traced cup product landing in
additive characters of the continuous compact H². Surjectivity of
this transpose detects the zero class of a compact cocycle.
-/
noncomputable section
namespace NewProof.Temporary.PT.ByInertia
open Moving Inertia ContinuousCompactObstruction ContinuousRingLowDegree
set_option maxRecDepth 7000
set_option maxHeartbeats 240000
variable {G P B Γ L Q M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Fintype L] [DecidableEq P] {X : Sites G P B} {t : L → B} {π : G →* Q}
    {m : ℕ} [AddCommGroup M] [Module (ZMod m) M] [TopologicalSpace M] [DiscreteTopology M]
    {σ : Q →* Γ} {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
    (H : ByInertia X (places X t) π) (lc : IsLocallyConstant σ)
local notation "A" => ZMod m
open GroundTheory.ProfCoh
variable {χ : Γ →* (ZMod m)ˣ} {inv : Invariants X m}
    (T : TraceInputs X (χ.comp (σ.comp π)) inv t)
local notation "U" => ordinaryH H ρ lc
local notation "D" => cartier σ ρ χ lc
local notation "L₁" => dualH1 X (σ.comp π) ρ χ (places X t)
local notation "Z₂" => compactH2 X (σ.comp π) ρ t

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem pull_support (H : ByInertia X (places X t) π) (σ : Q →* Γ) :
    X.Supported (places X t) (σ.comp π) := by
  intro r hr g hg
  rw [MonoidHom.comp_apply,H.inertia r hr g hg,map_one]

def cupOnQuotient : U →ₗ[A] (D).H1 →ₗ[A] compactH3 X (χ.comp (σ.comp π)) t :=
  let E := compactEquiv H (ρ:=ρ) lc
  let F := dualEquiv H (ρ:=ρ) (χ:=χ) lc
  let c := compactCup (σ:=σ.comp π) (ρ:=ρ) (χ:=χ) (lc.comp_continuous H.quotient.continuous)
    (H.pull_support σ)
  ((c.comp E.toLinearMap).flip.comp F.toLinearMap).flip

def transpose : (D).H1 →+ U →+ QZ where
  toFun y := (zmodToQZ m).comp
    (T.trace.comp ((cupOnQuotient H (ρ:=ρ) (χ:=χ) lc).flip y)).toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    change zmodToQZ m (T.trace (cupOnQuotient H (ρ:=ρ) (χ:=χ) lc z 0)) = 0
    rw [map_zero,map_zero,map_zero]
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    let c := cupOnQuotient H (ρ:=ρ) (χ:=χ) lc z
    change zmodToQZ m (T.trace (c (x+y))) =
      zmodToQZ m (T.trace (c x)) + zmodToQZ m (T.trace (c y))
    rw [map_add,map_add,map_add]

theorem transpose_apply (y : (D).H1) (z : U) :
    transpose H (ρ:=ρ) lc T y z =
      zmodToQZ m (T.trace (compactCup (σ:=σ.comp π) (ρ:=ρ) (χ:=χ)
        (lc.comp_continuous H.quotient.continuous) (H.pull_support σ)
        (compactEquiv H (ρ:=ρ) lc z) (dualEquiv H (ρ:=ρ) (χ:=χ) lc y))) := rfl

theorem detects (pt : Function.Surjective (transpose H (ρ:=ρ) lc T)) :
    Nondegenerate T ρ (lc.comp_continuous H.quotient.continuous) (H.pull_support σ) := by
  intro z hz
  obtain ⟨w,rfl⟩ := (compactEquiv H (ρ:=ρ) lc).surjective z
  suffices w = 0 by rw [this,map_zero]
  by_contra h
  obtain ⟨f,hf⟩ := QZ.exists_apply_ne_zero h
  obtain ⟨y,rfl⟩ := pt f
  apply hf
  rw [transpose_apply,hz,map_zero]

#print axioms cupOnQuotient
#print axioms transpose
#print axioms detects
end NewProof.Temporary.PT.ByInertia
end
