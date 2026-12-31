module

public import NewProof.WindowAlgebra
public import NewProof.ConeClass

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! §2.3. Continuous degree two of the shifted cone. A family can have
different source groups at different primes. The local terms in degrees
0, 1 and 2 enter with signs −res and −d. -/
noncomputable section
namespace NewProof.Window
open Matrix LiftingAudit ContinuousCompactObstruction ContinuousRingLowDegree
open scoped MatrixGroups
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {l : ℕ}

local notation "A" n => PrincipalAdicQuotient π n
local notation "T" => principalTraceZero I (A l)

/-- Common restriction maps and common action in the two lifting problems. -/
structure Family (π : R) (I G : Type) [Fintype I] [DecidableEq I] [Group G]
    [TopologicalSpace G] (L : V → Type) [∀ v, Group (L v)]
    [∀ v, TopologicalSpace (L v)] (l : ℕ) where
  loc : ∀ v, L v →* G
  hloc : ∀ v, Continuous (loc v)
  Q : G →* GL I (PrincipalAdicQuotient π l)
  hQ : IsLocallyConstant (Q : G → GL I (PrincipalAdicQuotient π l))

/-- Discrete topology for the finite coefficient module. -/
scoped instance topT (I B : Type) [Fintype I] [CommRing B] :
    TopologicalSpace (principalTraceZero I B) := ⊥

scoped instance discrT (I B : Type) [Fintype I] [CommRing B] :
    DiscreteTopology (principalTraceZero I B) := ⟨rfl⟩

scoped instance addTopT (I B : Type) [Fintype I] [CommRing B] :
    IsTopologicalAddGroup (principalTraceZero I B) :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }

scoped instance smulTopT (I B : Type) [Fintype I] [CommRing B] :
    ContinuousConstSMul B (principalTraceZero I B) := ⟨fun _ => continuous_of_discreteTopology⟩

namespace Family
variable (F : Family π I G L l)

abbrev cycles := CompactZ2 (A l) G T V L F.loc F.hloc (adjoint F.Q) (adjoint_continuous F.Q F.hQ)

abbrev d := boundary (A l) G T V L F.loc F.hloc (adjoint F.Q) (adjoint_continuous F.Q F.hQ)

/-- H² of the cone, before quotienting by any allowed local modifications. -/
abbrev H2c := ConeClass.H2c (A l) G T V L F.loc F.hloc (adjoint F.Q) (adjoint_continuous F.Q F.hQ)
abbrev cl := ConeClass.cl (A l) G T V L F.loc F.hloc (adjoint F.Q) (adjoint_continuous F.Q F.hQ)

/-- A lifting problem of width l based at level m with prescribed determinant
and local sections. Only their reductions modulo π^(m+l) are needed. -/
structure Problem (m : ℕ) where
  width : l ≤ m
  P : G →* GL I (A m)
  δ : G →* (A (m+l))ˣ
  σ : ∀ v, L v →* GL I (A (m+l))
  cP : IsLocallyConstant (P : G → GL I (A m))
  cδ : IsLocallyConstant (δ : G → (A (m+l))ˣ)
  cσ : ∀ v, IsLocallyConstant (σ v : L v → GL I (A (m+l)))
  act : ∀ g, red π width (P g) = F.Q g
  det : ∀ g, redU π (Nat.le_add_right m l) (δ g) = GeneralLinearGroup.det (P g)
  localP : ∀ v x, red π (Nat.le_add_right m l) (σ v x) = P (F.loc v x)
  localδ : ∀ v x, GeneralLinearGroup.det (σ v x) = δ (F.loc v x)

namespace Problem
variable {F} {m : ℕ} (D : F.Problem m)

structure Section where
  s : G → GL I (A (m+l))
  lc : IsLocallyConstant s
  unit : s 1 = 1
  proj : ∀ g, red π (Nat.le_add_right m l) (s g) = D.P g
  det : ∀ g, GeneralLinearGroup.det (s g) = D.δ g

theorem has_section (i : I) : Nonempty D.Section := by
  obtain ⟨s, h, one, pr, dt⟩ := exists_normalized_det_section
    (principalAdicReduce π (Nat.le_add_right m l)) (factorPow_surjective (principalAdicIdeal π) m l)
    (factorPow_kernel_square (principalAdicIdeal π) D.width) i D.P D.δ D.det D.cP D.cδ
  exact ⟨s, h, one, pr, dt⟩

variable {D}
local notation "inc" => insertSectionCoefficient (principalTraceZeroExp π m l D.width)

/-- The two equalities specify both components of the actual class at once. -/
structure Computes (s : D.Section) (z : F.cycles) : Prop where
  glob : ∀ g h, s.s g * s.s h = inc (z.val.1 (g,h)) * s.s (g*h)
  loc : ∀ v x, D.σ v x = inc (z.val.2 v x) * s.s (F.loc v x)

theorem common_action (s : D.Section) (g : G) (x : T) :
    principalSectionAction π m l s.s g x = adjoint F.Q g x := by
  have h : red π (Nat.le_add_left l m) (s.s g) = F.Q g := by
    rw [← D.act g, ← s.proj g, red_comp]
  exact congrArg (fun u => traceZeroConjugation u x) h

variable [IsDomain R]
theorem exists_cycle (hπ : π ≠ 0) (s : D.Section) : ∃ z : F.cycles, Computes s z := by
  obtain ⟨c, b, hc, hb, _, cg, cb⟩ := exists_actual_normalized_compact_defect
    π hπ m l D.width D.P D.δ s.s s.proj s.det F.loc D.σ D.localP D.localδ s.unit
  have ccont := actual_global_defect_locallyConstant π hπ m l D.width s.s s.lc c hc
  have bcont := fun v => actual_marking_defect_locallyConstant π hπ m l D.width s.s s.lc
    (F.loc v) (F.hloc v) (D.σ v) (D.cσ v) (b v) (hb v)
  let z : CompactTwo G T V L :=
    (⟨fun p : G × G => c p.1 p.2, ccont.continuous⟩, fun v => ⟨b v, (bcont v).continuous⟩)
  have hz : z ∈ F.cycles := by
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · apply ContinuousMap.ext
      rintro ⟨g,h,k⟩
      change adjoint F.Q g (c h k) - c (g*h) k + c g (h*k) - c g h = 0
      rw [← common_action s]
      exact cg g h k
    · funext v
      apply ContinuousMap.ext
      rintro ⟨x,y⟩
      change c (F.loc v x) (F.loc v y) +
        (adjoint F.Q (F.loc v x) (b v y) - b v (x*y) + b v x) = 0
      rw [← common_action s, show principalSectionAction π m l s.s (F.loc v x) (b v y) -
        b v (x*y) + b v x = -c (F.loc v x) (F.loc v y) from cb v x y, add_neg_cancel]
  exact ⟨⟨z,hz⟩, hc, hb⟩

#print axioms has_section
#print axioms exists_cycle
end Problem
end Family
end NewProof.Window
end
