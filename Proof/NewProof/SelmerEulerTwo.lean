module

public import NewProof.SelmerSystem
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Continuous second cohomology of a discrete module

All formulas use inhomogeneous cochains, including those at infinity.
The Tate correction at degree zero leaves d⁰ and all positive degrees
unchanged.
-/
noncomputable section
namespace NewProof.Selmer.Action
set_option maxRecDepth 7000
set_option maxHeartbeats 260000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (T : Action R G)


def C1 : Submodule R (G → T.M) where
  carrier := {f | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hx hy := IsLocallyConstant.add hx hy
  smul_mem' a _ hx := IsLocallyConstant.comp hx (fun x => a • x)

def Z2 : Submodule R (G → G → T.M) where
  carrier := {f | IsLocallyConstant (Function.uncurry f) ∧
    ∀ g h k, f g h + f (g*h) k = T.act g (f h k) + f g (h*k)}
  zero_mem' := ⟨IsLocallyConstant.const 0,fun _ _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨hx.1.add hy.1,?_⟩
    intro g h k
    simp only [Pi.add_apply,map_add]
    rw [add_add_add_comm,hx.2,hy.2,add_add_add_comm]
  smul_mem' := by
    intro a x hx
    refine ⟨hx.1.comp (fun t => a • t),?_⟩
    intro g h k
    simp only [Pi.smul_apply,map_smul,← smul_add,hx.2]

lemma lc_action {U : Type} [TopologicalSpace U] {f : U → G} (hf : Continuous f)
    {t : U → T.M} (ht : IsLocallyConstant t) :
    IsLocallyConstant (fun x => T.act (f x) (t x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [ht.eventually_eq x,((T.lc (t x)).comp_continuous hf).eventually_eq x]
    with y hy he
  rw [hy]
  exact he

variable [IsTopologicalGroup G]

def d1 : T.C1 →ₗ[R] T.Z2 where
  toFun f := ⟨fun x y => T.act x (f.val y) - f.val (x*y) + f.val x,by
    have h : IsLocallyConstant f.val := f.property
    exact ((T.lc_action continuous_fst (h.comp_continuous continuous_snd)).sub
      (h.comp_continuous continuous_mul)).add (h.comp_continuous continuous_fst),by
    intro g h k
    dsimp only
    rw [map_mul,LinearEquiv.mul_apply,map_add,map_sub,mul_assoc]
    abel⟩
  map_add' x y := by
    apply Subtype.ext
    funext g h
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    funext g h
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul,smul_add,smul_sub,
      RingHom.id_apply]

abbrev H2 := T.Z2 ⧸ T.d1.range

def res2 {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (loc : U →* G) (hloc : Continuous loc) : T.H2 →ₗ[R] (T.restrict loc hloc).H2 := by
  let z : T.Z2 →ₗ[R] (T.restrict loc hloc).Z2 := {
    toFun := fun c => ⟨fun x y => c.val (loc x) (loc y),
      c.property.1.comp_continuous (hloc.prodMap hloc),fun g h k => by
        dsimp only
        rw [map_mul,map_mul]
        exact c.property.2 _ _ _⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine T.d1.range.mapQ _ z ?_
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨f.val ∘ loc,(show IsLocallyConstant f.val from f.property).comp_continuous hloc⟩,?_⟩
  apply Subtype.ext
  funext x y
  change T.act (loc x) (f.val (loc y)) - f.val (loc (x*y)) + f.val (loc x) =
    T.act (loc x) (f.val (loc y)) - f.val (loc x * loc y) + f.val (loc x)
  rw [map_mul]

#print axioms res2
end NewProof.Selmer.Action
