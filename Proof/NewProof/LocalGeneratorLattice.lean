module

public import NewProof.LocalCycleLimit
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Evaluation on the generators identifies the lattice of continuous
trace-zero cocycles with the prescribed lattice of matrix tuples.
Saturation of the tuple lattice implies saturation in all cochains. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι β : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]

theorem matrixCobound_integral {σ : G →* GL ι R} (hs : Continuous σ)
    (B : Matrix ι ι R) : IntegralCycle σ (matrixCobound σ B) := by
  constructor
  · exact continuous_const.sub (((Units.continuous_val.comp hs).matrix_mul continuous_const).matrix_mul
      (Units.continuous_val.comp hs.inv))
  · intro g
    rw [matrixCobound, Matrix.trace_sub, Matrix.trace_mul_cycle]
    have he : (σ g)⁻¹.val * (σ g).val = 1 := (σ g).inv_val
    rw [he, one_mul, sub_self]
  · intro g h
    dsimp only [matrixCobound]
    rw [map_mul σ, _root_.mul_inv_rev, Units.val_mul, Units.val_mul,
      mul_sub, sub_mul, sub_add_sub_cancel]
    simp only [mul_assoc]

namespace GeneratorFamily

variable [IsTopologicalGroup G] {π : R} {w d t : ℕ} {gen : β → G}
  {σ₀ : G →* GL ι R} (F : GeneratorFamily π w d t gen σ₀)

def source (σ : G →* GL ι R) (hs : σ ∈ F.members) :
    Submodule R (Cochain G ι R) where
  carrier := {z | IntegralCycle σ z ∧ z ∘ gen ∈ F.L σ hs}
  zero_mem' := by
    refine ⟨⟨continuous_const, fun _ => Matrix.trace_zero ι R, ?_⟩, (F.L σ hs).zero_mem⟩
    intro g h
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
  add_mem' := by
    rintro z y ⟨⟨zc,zt,ze⟩,zm⟩ ⟨⟨yc,yt,ye⟩,ym⟩
    refine ⟨⟨zc.add yc, ?_, ?_⟩, (F.L σ hs).add_mem zm ym⟩
    · intro g
      rw [Pi.add_apply, Matrix.trace_add, zt, yt, add_zero]
    · intro g h
      simp only [Pi.add_apply, ze g h, ye g h, mul_add, add_mul]
      exact add_add_add_comm _ _ _ _
  smul_mem' := by
    rintro a z ⟨⟨zc,zt,ze⟩,zm⟩
    refine ⟨⟨continuous_const.smul zc, ?_, ?_⟩, (F.L σ hs).smul_mem a zm⟩
    · intro g
      rw [Pi.smul_apply, Matrix.trace_smul, zt, smul_zero]
    · intro g h
      simp only [Pi.smul_apply, ze g h, smul_add, Matrix.mul_smul, Matrix.smul_mul]

def evaluate (σ : G →* GL ι R) (hs : σ ∈ F.members) :
    F.source σ hs →ₗ[R] F.L σ hs :=
  (((LinearMap.funLeft R (Matrix ι ι R) gen).comp (F.source σ hs).subtype).codRestrict
    _ (fun z => z.property.2))

variable [IsDomain R] [IsAdicComplete (principalAdicIdeal π) R]
  (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π))

include hp hi in
omit [IsTopologicalRing R] in
theorem lift (σ : G →* GL ι R) (hs : σ ∈ F.members) (v : Cochain β ι R)
    (hv : v ∈ F.L σ hs) : ∃ z : Cochain G ι R, IntegralCycle σ z ∧ z ∘ gen = v := by
  apply realize_cycle F.dense hi
  intro r
  obtain ⟨a, har, τ, ht, hc⟩ := F.approximate σ hs r v hv
  obtain ⟨z, hz, hzgen, _⟩ := hc.divide hp har hi F.dense (F.continuous σ hs)
    (F.continuous τ ht) (fun g => (F.det τ ht g).trans (F.det σ hs g).symm)
  exact ⟨z,hz,hzgen⟩

include hp hi in
theorem evaluate_bijective (σ : G →* GL ι R) (hs : σ ∈ F.members) :
    Function.Bijective (F.evaluate σ hs) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (integral_cycle_ext F.dense hi x.property.1 y.property.1
      (congrArg Subtype.val hxy))
  · rintro ⟨v,hv⟩
    obtain ⟨z,hz,he⟩ := F.lift hp hi σ hs v hv
    exact ⟨⟨z,hz,he.symm ▸ hv⟩,Subtype.ext he⟩

include hp hi in
theorem saturated_source (σ : G →* GL ι R) (hs : σ ∈ F.members) (z : Cochain G ι R)
    (hz : π • z ∈ F.source σ hs) : z ∈ F.source σ hs := by
  have hm : z ∘ gen ∈ F.L σ hs := F.saturated σ hs _ hz.2
  obtain ⟨y,hy,he⟩ := F.lift hp hi σ hs _ hm
  have hys : y ∈ F.source σ hs := ⟨hy,he.symm ▸ hm⟩
  have hzy : π • z = π • y := integral_cycle_ext F.dense hi hz.1
    ((F.source σ hs).smul_mem π hys).1 (congrArg (π • ·) he.symm)
  have hzy' : z = y := smul_right_injective (Cochain G ι R) hp hzy
  exact hzy'.symm ▸ hys

variable [Finite β] [IsDiscreteValuationRing R]

def lattice (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π))
    (σ : G →* GL ι R) (hs : σ ∈ F.members) : Lattice π t σ :=
  let e := LinearEquiv.ofBijective (F.evaluate σ hs) (F.evaluate_bijective hp hi σ hs)
  { Z := F.source σ hs
    finite := Module.Finite.equiv e.symm
    free := Module.Free.of_equiv e.symm
    rank := e.finrank_eq.trans (F.dim σ hs)
    continuous := fun _ hz => hz.1.continuous
    trace := fun _ hz => hz.1.tr
    cocycle := fun _ hz => hz.1.cycle
    saturated := F.saturated_source hp hi σ hs
    cobound := fun B => ⟨matrixCobound_integral (F.continuous σ hs) B, F.cobound σ hs B⟩ }

include hp hi in
theorem lattice_restrict (σ : G →* GL ι R) (hs : σ ∈ F.members) :
    (fun z => z ∘ gen) '' ((F.lattice hp hi σ hs).Z : Set (Cochain G ι R)) =
      (F.L σ hs : Set (Cochain β ι R)) := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz.2
  · intro hv
    obtain ⟨z,hz,he⟩ := F.lift hp hi σ hs v hv
    exact ⟨z,⟨hz,he.symm ▸ hv⟩,he⟩

#print axioms lattice
#print axioms lattice_restrict

end GeneratorFamily
end NewProof.Local
