module

public import NewProof.SelmerEulerTwo
public import DegreeOneCocycleModel

@[expose] public section


/-!
# Discrete representations of a group identified with a decomposition group

We realize the continuous action on the original abelian group, with
the lifted integer scalars used by the local class field theory library.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open NewProof.Selmer GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (T : NewProof.Selmer.Action ℤ G) (e : H ≃* G) (he : Continuous e)

def action : Representation (ULift.{0} ℤ) H T.M where
  toFun g :=
    { toFun := T.act (e g)
      map_add' := map_add (T.act (e g))
      map_smul' := by
        rintro ⟨m⟩ x
        exact (T.act (e g)).map_smul m x }
  map_one' := by
    apply LinearMap.ext
    intro x
    change T.act (e 1) x = x
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change T.act (e (g*h)) x = T.act (e g) (T.act (e h) x)
    rw [map_mul,map_mul,LinearEquiv.mul_apply]

abbrev rep (T : NewProof.Selmer.Action ℤ G) (e : H ≃* G) (_he : Continuous e) :
    Rep (ULift.{0} ℤ) H := Rep.of (action T e)

theorem rep_apply (g : H) (x : T.M) :
    (rep T e he).ρ g x = T.act (e g) x := rfl

instance discrete : IsDiscreteRep (rep T e he) where
  isOpen_stabilizer x := ((T.lc x).comp_continuous he).isOpen_fiber x

variable [IsTopologicalGroup H]
def invIso {k : Type} [CommRing k] (A : Rep k H) [IsDiscreteRep A] :
    A.ρ.invariants ≃+ cohomology A 0 :=
  (H0Iso A).toLinearEquiv.toAddEquiv.symm

def zero : T.H0 ≃+ cohomology (rep T e he) 0 := by
  let i : T.H0 ≃+ (rep T e he).ρ.invariants :=
    { toFun := fun x => ⟨x.val,fun g => (T.invariant_iff x.val).mp x.property (e g)⟩
      invFun := fun x => ⟨x.val,(T.invariant_iff x.val).mpr fun g => by
        obtain ⟨h,rfl⟩ := e.surjective g
        exact x.property h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact i.trans (invIso (rep T e he))

section Quot
variable {X Y : Type} [AddCommGroup X] [iX : Module ℤ X] [AddCommGroup Y]
def quotientEquiv (N : Submodule ℤ X) (f : X →+ Y)
    (surj : Function.Surjective f) (ker : ∀ x, f x = 0 ↔ x ∈ N) : (X ⧸ N) ≃+ Y := by
  let a : X →ₗ[ℤ] Y :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro m x
        have hx := @Int.cast_smul_eq_zsmul ℤ X _ _ iX m x
        rw [Int.cast_id] at hx
        exact (congrArg f hx).trans (map_zsmul f m x) }
  let b := N.liftQ a (fun x hx => (ker x).mpr hx)
  apply AddEquiv.ofBijective b.toAddMonoidHom
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := N.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero N).mpr ((ker x).mp hx)
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    exact ⟨N.mkQ x,rfl⟩
end Quot

#print axioms zero
#print axioms quotientEquiv
end GlobalProof.FF.Euler
end
