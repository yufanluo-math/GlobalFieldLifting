module

public import NewProof.IntegralWindow
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The old local targets in the mixed step. The change in the compact
obstruction is computed on the cone itself. The annihilator argument is
then applied to the actual shortened obstruction of Lemma 2.2. -/
noncomputable section
namespace NewProof.Mixed
open Matrix LiftingAudit NewProof.Window
open scoped NewProof.Window
set_option maxRecDepth 6500

section Dual
variable {p : ℕ} [Fact p.Prime] {B U : Type} [AddCommGroup B] [Module (ZMod p) B] [Finite B]
variable [AddCommGroup U]

/-- The annihilator calculation does not require a choice of a basis of
the test classes or of the space of allowed changes. -/
theorem cancel_functional (v : U →+ (B →+ ZMod p)) (e : B →+ ZMod p)
    (h : ∀ y, (∀ u, v u y = 0) → e y = 0) :
    ∃ u, ∀ y, e y + v u y = 0 := by
  let : FiniteDimensional (ZMod p) B := Module.Finite.of_finite
  let d : U →+ Module.Dual (ZMod p) B :=
    { toFun := fun u => (v u).toZModLinearMap p
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro u w; rw [map_add]; rfl }
  let W := AddSubgroup.toZModSubmodule p d.range
  let t : Module.Dual (ZMod p) B := (-e).toZModLinearMap p
  have ht : t ∈ W.dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro ℓ hℓ
    obtain ⟨y,rfl⟩ := (Module.evalEquiv (ZMod p) B).surjective ℓ
    change -e y = 0
    rw [neg_eq_zero]
    exact h y (fun u => (Submodule.mem_dualAnnihilator _).mp hℓ (d u) ⟨u,rfl⟩)
  rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at ht
  obtain ⟨u,hu⟩ := AddMonoidHom.mem_range.mp (show t ∈ d.range from ht)
  refine ⟨u,fun y => ?_⟩
  have he : v u y = -e y := LinearMap.congr_fun hu y
  rw [he,add_neg_cancel]
end Dual

variable {R ι G V : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {w a m : ℕ} {F : Family π ι G L w}

/-- A variation changes the local targets by the specified local cochains;
its global two-cochain vanishes. -/
structure Variation (D D' : F.Problem a) (z : F.cycles) : Prop where
  base : D'.P = D.P
  det : D'.δ = D.δ
  global_zero : ∀ g h, z.val.1 (g,h) = 0
  local_change : ∀ v x, D'.σ v x =
    insertSectionCoefficient (principalTraceZeroExp π a w D.width) (z.val.2 v x) * D.σ v x

variable [IsDomain R]

/-- A cycle supported on the local terms defines genuine homomorphisms
at the upper precision. This constructs the variation from the cocycle
identity in the cone, including the determinant and continuity checks. -/
theorem variation_exists (D : F.Problem a) (hπ : π ≠ 0) (z : F.cycles)
    (hz : ∀ g h, z.val.1 (g,h) = 0) : ∃ D', Variation D D' z := by
  let inc := insertSectionCoefficient (principalTraceZeroExp (ι:=ι) π a w D.width)
  let b := z.val.2
  have hcoc (v : V) (x y : L v) :
      b v (x*y) = b v x + adjoint F.Q (F.loc v x) (b v y) := by
    have ht := LinearMap.mem_ker.mp z.property
    have ht' := ContinuousMap.congr_fun (congrFun (congrArg Prod.snd ht) v) (x,y)
    change z.val.1 (F.loc v x,F.loc v y) +
      (adjoint F.Q (F.loc v x) (b v y) - b v (x*y) + b v x) = 0 at ht'
    rw [hz,zero_add,add_comm,← add_sub_assoc,sub_eq_zero] at ht'
    exact ht'.symm
  have ha (v : V) (x : L v) :
      red π (Nat.le_add_left w a) (D.σ v x) = F.Q (F.loc v x) := by
    rw [← D.act,← D.localP,red_comp]
  have hconj (v : V) (x y : L v) :
      D.σ v x * inc (b v y) = inc (adjoint F.Q (F.loc v x) (b v y)) * D.σ v x := by
    have he : principalSectionAction π a w (D.σ v) x (b v y) =
        adjoint F.Q (F.loc v x) (b v y) :=
      congrArg (fun U => traceZeroConjugation U (b v y)) (ha v x)
    rw [← he]
    exact principalSectionAction_conj π a w D.width (D.σ v) x (b v y)
  let σ' (v : V) := MonoidHom.mk' (fun x => inc (b v x) * D.σ v x) (by
    intro x y
    rw [hcoc v x y,show inc (b v x + adjoint F.Q (F.loc v x) (b v y)) =
      inc (b v x) * inc (adjoint F.Q (F.loc v x) (b v y)) from
      map_mul (principalTraceZeroExp π a w D.width) _ _,map_mul]
    rw [mul_assoc (inc (b v x)) _ (inc (b v y) * D.σ v y),
      ← mul_assoc (D.σ v x),hconj]
    simp only [mul_assoc])
  have hc (v : V) : IsLocallyConstant (σ' v : L v → _) := by
    have hb := (IsLocallyConstant.of_discrete inc).comp_continuous (b v).continuous
    exact hb.mul (D.cσ v)
  let D' : F.Problem a :=
    { D with
      σ := σ'
      cσ := hc
      localP := by
        intro v x
        change red π (Nat.le_add_right a w) (inc (b v x) * D.σ v x) = _
        have h : red π (Nat.le_add_right a w) (inc (b v x)) = 1 :=
          (principalTraceZeroExp_one π hπ a w D.width (b v x)).1
        rw [map_mul,h,one_mul,D.localP]
      localδ := by
        intro v x
        change GeneralLinearGroup.det (inc (b v x) * D.σ v x) = _
        have h : GeneralLinearGroup.det (inc (b v x)) = 1 :=
          (principalTraceZeroExp_one π hπ a w D.width (b v x)).2
        rw [map_mul,h,one_mul,D.localδ] }
  exact ⟨D',rfl,rfl,hz,fun _ _ => rfl⟩

theorem Variation.class_change {D D' : F.Problem a} {z : F.cycles} (h : Variation D D' z)
    (hπ : π ≠ 0) (i₀ : ι) :
    D'.obstruction hπ i₀ = D.obstruction hπ i₀ + F.cl z := by
  obtain ⟨s⟩ := D.has_section i₀
  obtain ⟨c,hc⟩ := Family.Problem.exists_cycle hπ s
  let s' : D'.Section :=
    { s := s.s
      lc := s.lc
      unit := s.unit
      proj := fun g => (s.proj g).trans (DFunLike.congr_fun h.base.symm g)
      det := fun g => (s.det g).trans (DFunLike.congr_fun h.det.symm g) }
  let inc := insertSectionCoefficient (principalTraceZeroExp (ι:=ι) π a w D.width)
  have h' : Family.Problem.Computes s' (z+c) := by
    constructor
    · intro g k
      change s.s g * s.s k = inc (z.val.1 (g,k)+c.val.1 (g,k))*s.s (g*k)
      rw [h.global_zero,zero_add]
      exact hc.glob g k
    · intro v x
      change D'.σ v x = inc (z.val.2 v x + c.val.2 v x)*s.s (F.loc v x)
      rw [h.local_change,hc.loc,show inc (z.val.2 v x + c.val.2 v x) =
        inc (z.val.2 v x) * inc (c.val.2 v x) from
        map_mul (principalTraceZeroExp π a w D.width) _ _,mul_assoc]
  rw [Family.Problem.class_eq _ hπ i₀ h',Family.Problem.class_eq _ hπ i₀ hc,map_add,add_comm]

variable {p : ℕ} [Fact p.Prime] {B U : Type} [AddCommGroup B] [Finite B]
    [Module (ZMod p) B] [Module (PrincipalAdicQuotient π w) B] [AddCommGroup U]

/-- Use the diagonal annihilation bound on the dual classes, then select a
single simultaneous local change. Neither the vanishing of the original
obstruction nor orthogonality on the entire dual group is assumed. -/
theorem cancel_old_obstruction (D : F.Problem m) (hπ : π ≠ 0) (i₀ : ι)
    (hw : 2 ≤ w) (hm : 3*w ≤ m)
    (pair : F.H2c →+ (B →+ ZMod p))
    (balanced : ∀ (r : PrincipalAdicQuotient π w) (x : F.H2c) (y : B),
      pair (r • x) y = pair x (r • y))
    (z : U →+ F.cycles)
    (local_only : ∀ u g h, (z u).val.1 (g,h) = 0)
    (diag : ∀ y, (∀ u, pair (F.cl (z u)) y = 0) → (principalAdicMk π w π)^(w-1) • y = 0) :
    ∃ (u : U) (D' : F.Problem (m-w+1)),
      Variation (D.shorten (by omega) (by omega)) D' (z u) ∧
      ∀ y, pair (D'.obstruction hπ i₀) y = 0 := by
  let A := D.shorten (a:=m-w+1) (by omega) (by omega)
  let v := pair.comp (F.cl.toAddMonoidHom.comp z)
  have hv : ∀ y, (∀ u, v u y = 0) → pair (A.obstruction hπ i₀) y = 0 := by
    intro y hy
    exact D.pairs_zero hπ i₀ hw (by omega) pair balanced y (diag y hy)
  obtain ⟨u,hu⟩ := cancel_functional v (pair (A.obstruction hπ i₀)) hv
  obtain ⟨D',hd⟩ := variation_exists A hπ (z u) (local_only u)
  refine ⟨u,D',hd,fun y => ?_⟩
  rw [hd.class_change hπ i₀,map_add,AddMonoidHom.add_apply]
  exact hu y

end NewProof.Mixed
