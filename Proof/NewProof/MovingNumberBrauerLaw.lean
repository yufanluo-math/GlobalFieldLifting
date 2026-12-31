module

public import NewProof.MovingNumberBoundaries
public import NewProof.TemporaryCochains

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A common scalar Brauer law for all moving and temporary-prime arguments

The local map vanishes exactly on coboundaries on continuous cocycles.
The global formula sums over places, with arbitrary prolongations. No
specially shaped extension, deformation, or unramified vanishing appears
in either arithmetic input.
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia
set_option maxRecDepth 6000
set_option maxHeartbeats 280000
variable {G P B : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m} {Sa : Finset P}


structure BrauerLaw (X : Sites G P B) (ε : G →* (ZMod m)ˣ) (inv : Invariants X m) : Prop where
  localInvariant : ∀ r, ∀ c : X.decomp r → X.decomp r → ZMod m,
    IsLocallyConstant (Function.uncurry c) → Closed (ε.comp (X.decomp r).subtype) c →
      (inv r c = 0 ↔ Coboundary (ε.comp (X.decomp r).subtype) c)
  sum : ∀ c : G → G → ZMod m, IsLocallyConstant (Function.uncurry c) → Closed ε c →
    ∃ u : P → ZMod m, (∀ r, inv r (restrict₂ X r c) = u (X.prime r)) ∧
      ∃ T : Finset P, (∀ v ∉ T, u v = 0) ∧ ∑ v ∈ T, u v = 0

structure Away (X : Sites G P B) (Sa : Finset P) : Prop where
  compact : ∀ r, X.prime r ∉ Sa → CompactSpace (X.decomp r)
  free : ∀ r, X.prime r ∉ Sa → UnramifiedFree X r
  normal : ∀ r, X.prime r ∉ Sa → InertialNormal X r

theorem restrict_lc {c : G → G → ZMod m} (lc : IsLocallyConstant (Function.uncurry c)) :
    IsLocallyConstant (Function.uncurry (restrict₂ X r c)) :=
  lc.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)

omit [TopologicalSpace G] in
theorem restrict_closed {c : G → G → ZMod m} (h : Closed ε c) :
    Closed (ε.comp (X.decomp r).subtype) (restrict₂ X r c) :=
  fun x y z => h x y z

omit [TopologicalSpace G] in
theorem restrict_unram {c : G → G → ZMod m}
    (hu : ∀ g ∈ X.decomp r, ∀ h ∈ X.decomp r, ∀ u ∈ X.inertia r, ∀ v ∈ X.inertia r,
      c (g*u) (h*v) = c g h) : UnramLocal₂ X r (restrict₂ X r c) := by
  intro a ha x y
  constructor
  · have e := hu x x.property y y.property a ha 1 (X.inertia r).one_mem
    rw [mul_one] at e
    exact e
  · have e := hu x x.property y y.property 1 (X.inertia r).one_mem a ha
    rw [mul_one] at e
    exact e

theorem BrauerLaw.local_split (br : BrauerLaw X ε inv) {c : G → G → ZMod m}
    (lc : IsLocallyConstant (Function.uncurry c)) (hc : Closed ε c) :
    inv r (restrict₂ X r c) = 0 ↔ LocalSplit X ε c r := by
  rw [br.localInvariant _ _ (restrict_lc lc) (restrict_closed hc)]
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨fun x => -f x,hf.comp Neg.neg,?_⟩
    intro x y
    have eq : c x y = (ε x).val * f y - f (x*y) + f x := h x y
    change -f (x*y) = -f x + (ε x).val * -f y + c x y
    rw [eq,mul_neg]
    abel
  · rintro ⟨z,hz,h⟩
    refine ⟨fun x => -z x,hz.comp Neg.neg,?_⟩
    intro x y
    change c x y = (ε x).val * -z y - -z (x*y) + -z x
    rw [h,mul_neg]
    abel

variable [IsTopologicalGroup G]

theorem BrauerLaw.boundary (br : BrauerLaw X ε inv) (lc : IsLocallyConstant ε) :
    Temporary.BoundaryLaw X ε inv := by
  intro r f hf
  exact (br.localInvariant r _
    (continuous_delta (ε := ε.comp (X.decomp r).subtype) (lc.comp_continuous continuous_subtype_val) f hf)
    (closed_delta f)).mpr ⟨f,hf,fun _ _ => rfl⟩

variable [NeZero m]

theorem BrauerLaw.unram (br : BrauerLaw X ε inv) (away : Away X Sa)
    (lc : IsLocallyConstant ε) (hr : X.prime r ∉ Sa)
    (eu : ∀ g ∈ X.inertia r, ε g = 1) (w : X.decomp r → X.decomp r → ZMod m)
    (hw : IsLocallyConstant (Function.uncurry w)) (hu : UnramLocal₂ X r w)
    (hc : Closed (ε.comp (X.decomp r).subtype) w) : inv r w = 0 := by
  let := away.compact r hr
  exact (br.localInvariant r w hw hc).mpr (unram_boundary (away.free r hr) (away.normal r hr)
    _ (lc.comp_continuous continuous_subtype_val) (fun g hg => eu g hg) w hw hu hc)

omit [IsTopologicalGroup G] [NeZero m] in
theorem closed_of_two {c : G → G → ZMod m} (hc : TwoCocycle ε c) : Closed ε c := by
  intro x y z
  rw [show c x y = (ε x).val * c y z + c x (y*z) - c (x*y) z from
    eq_sub_iff_add_eq.mpr (hc.assoc x y z)]
  abel

#print axioms BrauerLaw.unram
#print axioms BrauerLaw.boundary
end NewProof.Moving.Number
