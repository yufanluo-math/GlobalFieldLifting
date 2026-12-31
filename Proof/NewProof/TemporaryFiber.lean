module

public import NewProof.WindowAlgebra
public import NewProof.MixedHeights
public import NewProof.InertiaLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The finite embedding problem over the joint image

The first component is a new matrix at height a+w. The second component
remembers the old joint image, including the full determinant. The old and
new matrix entries must agree only at height a.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit
variable {R ι J G : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group J] [Group G]
    {I : Ideal R} {a m w : ℕ}

def fiber (A : J →* GL ι (trunc I m)) (δ : J →* Rˣ) (ha : a ≤ m) (w : ℕ) :
    Subgroup (GL ι (trunc I (a+w)) × J) where
  carrier := {x | GeneralLinearGroup.map (red I (Nat.le_add_right a w)) x.1 =
    GeneralLinearGroup.map (red I ha) (A x.2) ∧
    GeneralLinearGroup.det x.1 = Units.map (proj I (a+w)).toMonoidHom (δ x.2)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq,Prod.fst_mul,Prod.snd_mul,map_mul,hx.1,hx.2,hy.1,hy.2,and_self]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq,Prod.fst_inv,Prod.snd_inv,map_inv,hx.1,hx.2,and_self]

namespace fiber
variable (A : J →* GL ι (trunc I m)) (δ : J →* Rˣ) (ha : a ≤ m) (w : ℕ)

abbrev mat : fiber A δ ha w →* GL ι (trunc I (a+w)) :=
  (MonoidHom.fst _ _).comp (fiber A δ ha w).subtype
abbrev pr : fiber A δ ha w →* J :=
  (MonoidHom.snd _ _).comp (fiber A δ ha w).subtype

variable {A δ ha w}

theorem ext {x y : fiber A δ ha w} (hm : mat A δ ha w x = mat A δ ha w y)
    (hp : pr A δ ha w x = pr A δ ha w y) : x = y := Subtype.ext (Prod.ext hm hp)

theorem eq (x : fiber A δ ha w) :
    GeneralLinearGroup.map (red I (Nat.le_add_right a w)) (mat A δ ha w x) =
      GeneralLinearGroup.map (red I ha) (A (pr A δ ha w x)) := x.property.1

theorem det (x : fiber A δ ha w) :
    GeneralLinearGroup.det (mat A δ ha w x) =
      Units.map (proj I (a+w)).toMonoidHom (δ (pr A δ ha w x)) := x.property.2

theorem gamma {x : fiber A δ ha w} (hx : x ∈ (pr A δ ha w).ker) :
    mat A δ ha w x ∈ Graded.gamma (layerIdeal I (a+w)) a := by
  have h := MonoidHom.mem_ker.mp hx
  refine ⟨?_,MonoidHom.mem_ker.mpr ?_⟩
  · change _ ∈ principal _ _
    rw [Mixed.layer_principal I (Nat.le_add_right a w),MonoidHom.mem_ker,eq,h,map_one,map_one]
  · rw [det,h,map_one,map_one]

theorem onto (i : ι) (hw : w ≤ a) (ha : a ≤ m) (hd : ∀ g, GeneralLinearGroup.det (A g) =
    Units.map (proj I m).toMonoidHom (δ g)) : Function.Surjective (pr A δ ha w) := by
  intro g
  obtain ⟨Y,hY,dY⟩ := exists_linear_lift_with_det (red I (Nat.le_add_right a w))
    (factorPow_surjective I a w) (factorPow_kernel_square I hw) i
    (GeneralLinearGroup.map (red I ha) (A g)) (Units.map (proj I (a+w)).toMonoidHom (δ g))
    (by rw [GeneralLinearGroup.map_det,hd]; rfl)
  exact ⟨⟨(Y,g),hY,dY⟩,rfl⟩

variable (A δ ha w)

/-- Simultaneous reduction of the full problem to the short problem. -/
def shorten : fiber A δ le_rfl w →* fiber A δ ha w := by
  let D := GeneralLinearGroup.map (n:=ι) (red I (Nat.add_le_add_right ha w))
  refine ((D.comp (mat A δ le_rfl w)).prod (pr A δ le_rfl w)).codRestrict _ ?_
  intro x
  constructor
  · change GeneralLinearGroup.map _ (D (mat A δ le_rfl w x)) =
      GeneralLinearGroup.map _ (A (pr A δ le_rfl w x))
    unfold D
    rw [Mixed.red_chain,← Mixed.red_chain I ha (Nat.le_add_right m w),eq,Mixed.red_chain]
  · change GeneralLinearGroup.det (D (mat A δ le_rfl w x)) =
      Units.map _ (δ (pr A δ le_rfl w x))
    unfold D
    rw [GeneralLinearGroup.map_det,det]
    rfl

variable {A δ ha w}

theorem short_mat (ha : a ≤ m) (x : fiber A δ le_rfl w) :
    mat A δ ha w (shorten A δ ha w x) =
      GeneralLinearGroup.map (red I (Nat.add_le_add_right ha w)) (mat A δ le_rfl w x) := rfl

theorem short_pr (ha : a ≤ m) (x : fiber A δ le_rfl w) :
    pr A δ ha w (shorten A δ ha w x) = pr A δ le_rfl w x := rfl

variable [TopologicalSpace G] {P B : Type} {X : Sites G P B} {S : Finset P}
    {s : G → fiber A δ le_rfl w} {D : G →* J}

theorem short_section (ha : a ≤ m) (hs : Inertia.SectionAt X (pr A δ le_rfl w) D S s) :
    Inertia.SectionAt X (pr A δ ha w) D S (fun g => shorten A δ ha w (s g)) :=
  ⟨hs.proj,by rw [hs.norm,map_one],hs.lc.comp _,fun r hr g hg y =>
    congrArg _ (hs.sup r hr g hg y),fun g h e => congrArg _ (hs.through g h e)⟩

def short_lift (ha : a ≤ m) {r : B} (d : Inertia.LocalLift X (pr A δ le_rfl w) D r) :
    Inertia.LocalLift X (pr A δ ha w) D r where
  hom := (shorten A δ ha w).comp d.hom
  lc := d.lc.comp (shorten A δ ha w)
  lift := d.lift

#print axioms onto
#print axioms shorten
end fiber
end NewProof.Temporary
end
