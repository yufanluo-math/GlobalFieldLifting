module

public import GroundTheory.ProfiniteCohomology.LocalTateDuality.TensorHomDualRepRootsOfUnityIsoCartierPairing
public import NewProof.SelmerFiniteDual

@[expose] public section


/-!
# Transporting the local Tate pairing in degree one
-/
noncomputable section
namespace GlobalProof.FF.Euler
open ValuativeRel GroundTheory.ProfCoh CategoryTheory NewProof.Selmer
attribute [local instance 2000] Rep.hV2
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 125000

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem transfer {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (t : A →+ B →+ QZ) (inj : Function.Injective t.flip)
    (u : X ≃+ A) (v : Y ≃+ B) :
    ∃ f : X →+ Y →+ RationalCircle, Function.Injective f.flip ∧
      ∀ x y, f x y = QZ.toAddCircle (t (u x) (v y)) := by
  let f : X →+ Y →+ RationalCircle := AddMonoidHom.mk'
    (fun x => QZ.toAddCircle.toAddMonoidHom.comp ((t (u x)).comp v.toAddMonoidHom)) (by
      intro x z
      apply AddMonoidHom.ext
      intro y
      change QZ.toAddCircle (t (u (x+z)) (v y)) =
        QZ.toAddCircle (t (u x) (v y)) + QZ.toAddCircle (t (u z) (v y))
      rw [map_add,map_add,AddMonoidHom.add_apply,map_add])
  refine ⟨f,?_,fun _ _ => rfl⟩
  intro y z h
  apply v.injective
  apply inj
  apply AddMonoidHom.ext
  intro a
  obtain ⟨x,rfl⟩ := u.surjective a
  exact QZ.toAddCircle.injective (DFunLike.congr_fun h x)

theorem tateTransfer {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (A B : Rep.{0} (ULift.{0} ℤ) Gal(E/F)) [IsDiscreteRep A] [IsDiscreteRep B] [Finite A]
    (hc : (Nat.card A : F) ≠ 0) (u : X ≃+ cohomology A 1) (v : Y ≃+ cohomology B 1)
    (φ : B ≅ cartierDual F E A) :
    ∃ f : X →+ Y →+ RationalCircle, Function.Injective f.flip ∧
      ∀ x y, f x y = QZ.toAddCircle (localDualityPairing F E A (r:=1) (s:=1) rfl
        (u x) ((cohomologyMap φ.hom 1).hom (v y))) :=
  transfer _ (bijective_localDualityPairing_flip A hc (show 1 + 1 = 2 from rfl)).1 u
    (v.trans (cohomologyAddEquivOfIso φ 1))

#print axioms tateTransfer
end GlobalProof.FF.Euler
end
