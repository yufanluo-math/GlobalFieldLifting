module

public import Unconditional.BrauerCup
public import Unconditional.EulerTwo
public import GroundTheory.ProfiniteCohomology.CyclicCupProf

@[expose] public section


/-! Local Tate evaluation in bidegree (2,0). A fixed vector in the
dual module gives an ordinary scalar-valued two-cocycle. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open GroundTheory.LocalField
set_option Elab.async false
attribute [local instance 2000] Rep.hV2
attribute [local instance 2500] Submodule.module
variable {K F E : Type} [Field K] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    {a : Point K} (C : LocalComparison a F E)
    {p j : ℕ} [Fact p.Prime] (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {T B : NewProof.Selmer.Action ℤ (D a)} {χ : D a →* ℤ_[p]ˣ}
    (e : FiniteDual T B χ j) [Finite (Euler.rep T C.e C.he)]
local notation "At" => Euler.rep T C.e C.he
local notation "Bt" => Euler.rep B C.e C.he

local instance finite_dual : IsDiscreteRep (cartierDual F E At) :=
  isDiscreteRep_cartierDual (K:=F) (L:=E) At

theorem local_cup_zero (φ : Bt ⟶ cartierDual F E At)
    (ev : ∀ (u : T.M) (v : B.M), (φ.hom v : At →ₗ[ULift.{0} ℤ] galUnits.{0} F E) u =
      Additive.ofMul (read C r 1 (e.e.pair u v)))
    (x : T.Z2) (y : B.H0) :
    QZ.toAddCircle (localDualityPairing F E At (r:=2) (s:=0) rfl
      (Euler.two T C.e C.he C.continuous_symm (T.d1.range.mkQ x))
      ((cohomologyMap φ 0).hom (Euler.zero B C.e C.he y))) =
      traceAt C r (inv F E) 1 (fun g h => e.e.pair (x.val g h) y.val) := by
  let y' : (Bt).ρ.invariants :=
    ⟨y.val,fun g => (B.invariant_iff y.val).mp y.property (C.e g)⟩
  obtain ⟨u,hu,huv⟩ := exists_cocycle_H0Iso_inv Bt y'
  have hy : Euler.zero B C.e C.he y = cohomologyπ Bt 0 u := hu.symm
  change QZ.toAddCircle (brauerInvOfIsSepClosure F E
    (cupPairing (cartierPairing F E At) (show 2 + 0 = 2 from rfl)
      (cohomologyπ At 2 (Euler.twoCycle T C.e C.he x))
      ((cohomologyMap φ 0).hom (Euler.zero B C.e C.he y)))) = _
  have hm : (cohomologyMap φ 0).hom (cohomologyπ Bt 0 u) =
      cohomologyπ _ 0 (HomologicalComplex.cyclesMap (cochainsMap φ) 0 u) :=
    cohomologyMap_cohomologyπ φ _
  rw [hy,hm,cupPairing_cohomologyπ]
  unfold traceAt
  apply trace_of_ulift
  intro v
  rw [cochainOf_cocycleι_cyclesMap_cupCocycles,cartierPairing_tmul,cochainOf_cocycleι_cyclesMap]
  have hl : (fun i : Fin 2 => v ⟨i,by omega⟩) = ![v 0,v 1] := by
    funext i; fin_cases i <;> rfl
  have fixed (g : Gal(E/F)) :
      (cartierDual F E At).ρ g (φ.hom (y' : Bt)) = φ.hom (y' : Bt) := by
    calc
      _ = φ.hom ((Bt).ρ g (y' : Bt)) := by rw [Rep.hom_comm_apply]
      _ = _ := congrArg φ.hom (y'.property g)
  rw [hl,Euler.twoCycle_apply]
  dsimp only
  rw [huv]
  dsimp only
  rw [fixed]
  exact ev _ _

#print axioms local_cup_zero
end GlobalProof.FF.Brauer
end
