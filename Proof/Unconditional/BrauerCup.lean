module

public import Unconditional.BrauerRepresentatives
public import Unconditional.EulerOne
public import GlobalProof.NormalizeRoots
public import NewProof.SelmerScalarCup
public import GroundTheory.ProfiniteCohomology.CupProducts.Pairing

@[expose] public section


/-! The local Tate cup product with the scalar trace used in the
lifting argument. Both cohomology classes are represented by the
given one-cocycles, transported through the comparison isomorphism. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option Elab.async false
attribute [local instance 2000] Rep.hV2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open GroundTheory.LocalField
variable {K F E : Type} [Field K] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    {a : Point K} (C : LocalComparison a F E)
    {p j : ℕ} [Fact p.Prime] (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {T B : NewProof.Selmer.Action ℤ (D a)} {χ : D a →* ℤ_[p]ˣ}
    (e : FiniteDual T B χ j) [Finite (Euler.rep T C.e C.he)]
local instance discrete_dual : IsDiscreteRep (cartierDual F E (Euler.rep T C.e C.he)) :=
  isDiscreteRep_cartierDual (K:=F) (L:=E) (Euler.rep T C.e C.he)

theorem local_cup (φ : (Euler.rep B C.e C.he) ⟶ cartierDual F E (Euler.rep T C.e C.he))
    (ev : ∀ (u : T.M) (v : B.M), (φ.hom v : (Euler.rep T C.e C.he) →ₗ[ULift.{0} ℤ] galUnits.{0} F E) u =
      Additive.ofMul (read C r 1 (e.e.pair u v)))
    (x : T.cycles) (y : B.cycles) :
    QZ.toAddCircle (localDualityPairing F E (Euler.rep T C.e C.he) (r:=1) (s:=1) rfl
      (Euler.one T C.e C.he C.continuous_symm (T.cl x))
      ((cohomologyMap φ 1).hom (Euler.one B C.e C.he C.continuous_symm (B.cl y)))) =
      traceAt C r (inv F E) 1 (Standard.cup e x y) := by
  change QZ.toAddCircle (brauerInvOfIsSepClosure F E
    (cupPairing (cartierPairing F E (Euler.rep T C.e C.he)) (show 1 + 1 = 2 from rfl)
      (cohomologyπ (Euler.rep T C.e C.he) 1 (Euler.oneCycle T C.e C.he x))
      ((cohomologyMap φ 1).hom (cohomologyπ (Euler.rep B C.e C.he) 1 (Euler.oneCycle B C.e C.he y))))) = _
  have hy : (cohomologyMap φ 1).hom (cohomologyπ (Euler.rep B C.e C.he) 1 (Euler.oneCycle B C.e C.he y)) =
      cohomologyπ _ 1 (HomologicalComplex.cyclesMap (cochainsMap φ) 1 (Euler.oneCycle B C.e C.he y)) :=
    cohomologyMap_cohomologyπ φ _
  rw [hy,cupPairing_cohomologyπ]
  unfold traceAt
  apply trace_of_ulift
  intro v
  rw [cochainOf_cocycleι_cyclesMap_cupCocycles,cartierPairing_tmul,cochainOf_cocycleι_cyclesMap]
  have hl : (fun i : Fin 1 => v ⟨i,by omega⟩) = ![v 0] := by
    funext i; fin_cases i; rfl
  have hr : (fun i : Fin 1 => v ⟨1+i,by omega⟩) = ![v 1] := by
    funext i; fin_cases i; rfl
  have hp : Fin.partialProd v ⟨1,by omega⟩ = v 0 := by simp [Fin.partialProd]
  have comm (g : Gal(E/F)) (b : B.M) :
      (cartierDual F E (Euler.rep T C.e C.he)).ρ g (φ.hom b) = φ.hom (((Euler.rep B C.e C.he)).ρ g b) := by rw [Rep.hom_comm_apply]
  rw [hl,hr,hp,Euler.oneCycle_apply]
  dsimp only
  rw [Euler.oneCycle_apply,comm]
  exact ev _ _

#print axioms local_cup
end GlobalProof.FF.Brauer
end
