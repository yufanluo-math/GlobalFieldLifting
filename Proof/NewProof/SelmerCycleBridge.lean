module

public import NewProof.SelmerLift
public import NewProof.SelmerCohomology
public import NewProof.LocalFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Relating local classes to the signed compact cone

An equivariant identification of coefficient modules induces an
additive equivalence on continuous cocycles. The transported
conditions are submodules over the finite quotient ring.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 7000

variable {R n G V : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {W : ℕ} {F : Family π n G L W}

local notation "A" => PrincipalAdicQuotient π W
local notation "T" => principalTraceZero n A

structure CycleBridge (F : Family π n G L W) (v : V) (D : Action R (L v)) where
  e : D.M ≃ₗ[R] T
  equiv : ∀ g x, e (D.act g x) = adjoint F.Q (F.loc v g) (e x)

namespace CycleBridge
variable {v : V} {D : Action R (L v)} (E : CycleBridge F v D)

def forward (z : D.cycles) : localCycles F v :=
  ⟨⟨fun g => E.e (z.val g),(z.property.1.comp E.e).continuous⟩,by
    apply ContinuousMap.ext
    rintro ⟨g,h⟩
    change adjoint F.Q (F.loc v g) (E.e (z.val h)) - E.e (z.val (g*h)) + E.e (z.val g) = 0
    rw [z.property.2,map_add,E.equiv]
    abel⟩

def backward (w : localCycles F v) : D.cycles :=
  ⟨fun g => E.e.symm (w.val g),by
    have hw : IsLocallyConstant (fun g => w.val g) :=
      (IsLocallyConstant.of_discrete (id : T → T)).comp_continuous w.val.continuous
    exact hw.comp E.e.symm,by
    intro g h
    apply E.e.injective
    rw [map_add,E.equiv,E.e.apply_symm_apply,E.e.apply_symm_apply,E.e.apply_symm_apply]
    have hzero := DFunLike.congr_fun (LinearMap.mem_ker.mp w.property) (g,h)
    change adjoint F.Q (F.loc v g) (w.val h) - w.val (g*h) + w.val g = 0 at hzero
    rw [add_comm,← add_sub_assoc,sub_eq_zero,eq_comm] at hzero
    exact hzero⟩

def cycles : D.cycles ≃+ localCycles F v where
  toFun := E.forward
  invFun := E.backward
  left_inv _ := Subtype.ext (funext fun _ => E.e.symm_apply_apply _)
  right_inv _ := Subtype.ext (ContinuousMap.ext fun _ => E.e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_add E.e _ _)

lemma scalar (r : R) (w : localCycles F v) :
    E.cycles.symm (principalAdicMk π W r • w) = r • E.cycles.symm w := by
  apply Subtype.ext
  funext g
  change E.e.symm (r • w.val g) = r • E.e.symm (w.val g)
  exact map_smul E.e.symm _ _

def transport (Z : Submodule R D.cycles) : Submodule A (localCycles F v) where
  carrier := {w | E.cycles.symm w ∈ Z}
  zero_mem' := by change E.cycles.symm 0 ∈ Z; rw [map_zero]; exact Z.zero_mem
  add_mem' hw hz := by
    change E.cycles.symm (_+_) ∈ Z
    rw [map_add]
    exact Z.add_mem hw hz
  smul_mem' r w hw := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
    change E.cycles.symm (principalAdicMk π W a • w) ∈ Z
    rw [E.scalar]
    exact Z.smul_mem a hw

lemma cobound (Z : Submodule R D.cycles) (h : D.d.range ≤ Z) (x : T) :
    localD F v x ∈ E.transport Z := by
  apply h
  change E.cycles.symm (localD F v x) ∈ D.d.range
  refine ⟨E.e.symm x,Subtype.ext (funext fun g => ?_)⟩
  change D.act g (E.e.symm x) - E.e.symm x =
    E.e.symm (adjoint F.Q (F.loc v g) x - x)
  apply E.e.injective
  rw [map_sub,E.equiv,E.e.apply_symm_apply,E.e.apply_symm_apply]

def asClass (Z : Submodule R D.cycles) : E.transport Z →+ D.H1 :=
  D.cl.toAddMonoidHom.comp (E.cycles.symm.toAddMonoidHom.comp (E.transport Z).subtype.toAddMonoidHom)

lemma range_class (Z : Submodule R D.cycles) (x : D.H1) :
    x ∈ Z.map D.cl ↔ ∃ w, E.asClass Z w = x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : E.cycles z ∈ E.transport Z := by
      change E.cycles.symm (E.cycles z) ∈ Z
      rwa [E.cycles.symm_apply_apply]
    exact ⟨⟨_,h⟩,congrArg D.cl (E.cycles.symm_apply_apply z)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,w.property,rfl⟩

#print axioms cobound
#print axioms range_class
end CycleBridge

lemma matrix_correction {G : Type} [Group G] {a : ℕ} (ha : W ≤ a)
    {z : Local.Cochain G n R} {σ τ : G →* GL n R} (h : Local.Corrects π a W z σ τ)
    (g : G) (X : T) (he : X.val = Local.modCochain π W z g) :
    GeneralLinearGroup.map (principalAdicMk π (a+W)) (τ g) =
      insertSectionCoefficient (principalTraceZeroExp π a W ha) X *
      GeneralLinearGroup.map (principalAdicMk π (a+W)) (σ g) := by
  rw [← mul_inv_eq_iff_eq_mul,← map_inv,← map_mul]
  apply Units.ext
  change (principalAdicMk π (a+W)).mapMatrix ((τ g).val * (σ g)⁻¹.val) =
    1 + principalMatrixShift π a W X.val
  rw [h g,map_add,map_one,he]
  congr 1

#print axioms matrix_correction
end NewProof.Selmer
