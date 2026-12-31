module

public import NewProof.DiagonalCompare

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Pulling cocycles back from a common finite quotient

No choice of a homomorphic section of either group map is used. A set
section suffices because the cocycle vanishes modulo scalars on the kernel.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries Graded IsLocalRing LiftingAudit
open scoped PowerSeries.WithPiTopology

variable {n G S k : Type*} [Fintype n] [DecidableEq n] [Group G] [CommRing S] [Field k]

theorem pullback {M Q : Type*} [Group M] [Group Q] [TopologicalSpace M]
    [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace S]
    {σ : M →* GL n S} {ρ : G →* GL n S} {f : G → Matrix n n S}
    (hf : Crossed ρ f) (a : G →* Q) (hk : ∀ g, a g = 1 → Congr (f g) 0)
    (e : M →* Q) (he : Continuous e) (h : e.range ≤ a.range)
    (hs : ∀ x g, e x = a g → σ x = ρ g) :
    ∃ F : M → Matrix n n S, Continuous F ∧ Crossed σ F ∧
      ∀ x g, e x = a g → Congr (F x) (f g) := by
  choose s hs' using (fun y : a.range => y.prop)
  let d : M → a.range := fun x => ⟨e x,h ⟨x,rfl⟩⟩
  let t := s ∘ d
  have ht (x : M) : a (t x) = e x := hs' (d x)
  let F := f ∘ t
  have hc : Continuous F :=
    (show Continuous (f ∘ s) from continuous_of_discreteTopology).comp (he.subtype_mk _)
  have hm (x : M) (g : G) (hx : e x = a g) : Congr (F x) (f g) :=
    congr_of_quotient hf a hk ((ht x).trans hx)
  refine ⟨F, hc, ?_, hm⟩
  intro x y
  rw [hs x (t x) (ht x).symm]
  exact (hm (x*y) (t x*t y) (by rw [map_mul, map_mul, ht, ht])).trans (hf _ _)

abbrev level (k : Type*) [Field k] (w : ℕ) := algebraMap k⟦X⟧ (Level k w)
abbrev lower (k : Type*) [Field k] (w : ℕ) :=
  principalAdicReduce (X : k⟦X⟧) (Nat.le_succ w)

theorem level_ker (k : Type*) [Field k] (w : ℕ) :
    RingHom.ker (level k w) = (Ideal.span {X})^w := Ideal.mk_ker

theorem level_nil (k : Type*) [Field k] (w : ℕ) :
    (Ideal.span {level k w X})^w = ⊥ := by
  rw [Ideal.span_singleton_pow (level k w X) w, ← map_pow, Ideal.span_singleton_eq_bot]
  apply RingHom.mem_ker.mp
  rw [level_ker, Ideal.span_singleton_pow]
  exact Ideal.subset_span rfl

theorem gl_factor {R : Type*} [CommRing R]
    {w : ℕ} {q : R →+* Level k (w+1)} {x : GL n k⟦X⟧} {y : GL n R}
    (h : GeneralLinearGroup.map (level k (w+1)) x = GeneralLinearGroup.map q y) :
    GeneralLinearGroup.map (level k w) x = GeneralLinearGroup.map ((lower k w).comp q) y :=
  congrArg (GeneralLinearGroup.map (lower k w)) h

variable [TopologicalSpace k] [DiscreteTopology k]

def LevelBounds (k : Type*) [Field k] [TopologicalSpace k] [DiscreteTopology k]
    (i₀ : n) (b c w : ℕ) : Prop :=
  (∀ F : model k i₀ → Matrix n n (Level k w),
    Continuous F → Crossed (levelRep w) F → Tests X F →
    ∃ B : Matrix n n (Level k w), ∀ g,
      Congr ((level k w X)^b • F g) (boundary (levelRep w) B g)) ∧
  (∀ Y : Matrix n n (Level k w),
    (∀ g : principalSL (n := n) (X : k⟦X⟧), Congr (ad (levelRep w g) Y) Y) →
    Congr ((level k w X)^c • Y) 0)

variable {R Δ : Type*} [CommRing R] [IsLocalRing R] [CommGroup Δ]
    {P : G →* GL n R} {δ : G →* Δ} {π : R} {u : Rˣ} {z : Δ}
    {p : ℕ} [Fact p.Prime] [CharP k p]

theorem MarkedImage.restrict_bounds (h : MarkedImage P δ π u z) (i₀ : n)
    (hπ : π ∈ maximalIdeal R) (hn : IsNilpotent (Ideal.span {π}))
    {r : ℕ} (hz : z^(p^r) = 1)
    {b c w : ℕ} (hb : LevelBounds k i₀ b c w)
    (q : R →+* Level k (w+1)) (hq : Function.Surjective q)
    (hk : RingHom.ker q = (Ideal.span {π})^(w+1)) (he : level k (w+1) X = q π)
    {f : G → Matrix n n (Level k w)}
    (hf : Crossed ((GeneralLinearGroup.map ((lower k w).comp q)).comp P) f)
    (htest : ∀ i, ∃ y, P y = marker i u ∧ δ y = z ∧ ∀ j l, f y j j = f y l l) :
    (∃ B, ∀ g, Congr ((level k w X)^b • f g)
      (boundary ((GeneralLinearGroup.map ((lower k w).comp q)).comp P) B g)) ∧
    (∀ Y, (∀ g, Congr (ad (GeneralLinearGroup.map ((lower k w).comp q) (P g)) Y) Y) →
      Congr ((level k w X)^c • Y) 0) := by
  let : TopologicalSpace Δ := ⊥
  let : DiscreteTopology Δ := ⟨rfl⟩
  let : DiscreteTopology (Level k (w+1)) := level_discrete _
  let a := record P δ q
  let ρ := (GeneralLinearGroup.map ((lower k w).comp q)).comp P
  have hr : (Ideal.span {π}).map ((lower k w).comp q) ≤ Ideal.span {level k w X} := by
    rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply, ← he]
    exact le_rfl
  have hkill : ∀ g, a g = 1 → Congr (f g) 0 :=
    h.record_vanish i₀ hπ hn (level_nil k w) q hk _ hr hf
  obtain ⟨e,ce,heq,he₁,hm⟩ := h.compare i₀ hπ hz q hq
    (by rw [hk]; exact Ideal.pow_le_self (by omega))
    (level k (w+1)) Ideal.Quotient.mk_surjective
    (by rw [level_ker]; exact Ideal.pow_le_self (by omega)) (level_continuous _) he
  have hrep (x : model k i₀) (g : G) (hx : e x = a g) : levelRep w x = ρ g :=
    gl_factor ((he₁ x).symm.trans (congrArg Prod.fst hx))
  obtain ⟨F,hc,hF,hFx⟩ := pullback hf a hkill e ce heq.le hrep
  have ht : Tests X F := by
    intro i x hx j l
    obtain ⟨y,hy,hy',hty⟩ := htest i
    have he' := hm i x y (Units.ext (hx.trans (marker_val principalUnit_val i).symm)) hy hy'
    exact sub_eq_zero.mp (((hFx x y he').diff j l).trans (sub_eq_zero.mpr (hty j l)))
  obtain ⟨B,hB⟩ := hb.1 F hc hF ht
  constructor
  · refine ⟨B,fun g => ?_⟩
    obtain ⟨x,hx⟩ := heq.ge (show a g ∈ a.range from ⟨g,rfl⟩)
    have he' := ((hFx x g hx).symm.scale ((level k w X)^b)).trans (hB x)
    unfold boundary at he' ⊢
    rw [hrep _ _ hx] at he'
    exact he'
  · intro Y hY
    apply hb.2 Y
    intro g
    let x : model k i₀ := ⟨g.val,ambient_le _ _ _ g.prop⟩
    obtain ⟨y,hy⟩ := heq.le (show e x ∈ e.range from ⟨x,rfl⟩)
    change Congr (ad (levelRep w x) Y) Y
    rw [hrep _ _ hy.symm]
    exact hY y

#print axioms MarkedImage.restrict_bounds
end NewProof.Diagonal
