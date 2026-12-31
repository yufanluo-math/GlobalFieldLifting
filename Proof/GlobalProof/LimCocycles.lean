module

public import GlobalProof.FiniteDualityBalance

@[expose] public section


/-!
# Continuous cochains for the compact cup

For (z,b) of degree two and y of degree one, the global component is
z cup y. We verify d(b cup res y) = -res(z cup y) at every prime.
-/
noncomputable section
namespace GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact
open GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)]
  {loc : ∀ i, L i →* Q} {hc : ∀ i, Continuous (loc i)}
  {T D : Action R Q} [TopologicalSpace T.M] [DiscreteTopology T.M]
  {ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)}
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "Z" => CompactZ2 R Q T.M V L loc hc T.act ht

variable (e : FiniteDual T D ε j)
def localCup (z : Z) (y : D.cycles) (i : V) (g h : L i) : RationalCircle :=
  e.e.pair (z.val.2 i g) (D.act (loc i g) (y.val (loc i h)))

theorem localCup_killed (z : Z) (y : D.cycles) (i : V) (g h : L i) :
    p^j • localCup e z y i g h = 0 := by
  rw [localCup,← AddMonoidHom.smul_apply,← map_nsmul,e.torsionT,map_zero]
  rfl

theorem localCup_lc (z : Z) (y : D.cycles) (i : V) :
    IsLocallyConstant (Function.uncurry (localCup e z y i)) := by
  have hb : IsLocallyConstant (fun x : L i × L i => z.val.2 i x.1) :=
    (IsLocallyConstant.iff_continuous _).mpr ((z.val.2 i).continuous.comp continuous_fst)
  exact (hb.prodMk (D.lc_action ((hc i).comp continuous_fst)
    (y.property.1.comp_continuous ((hc i).comp continuous_snd)))).comp
      (fun u => e.e.pair u.1 u.2)

theorem localCup_differential (z : Z) (y : D.cycles) (i : V) (g h k : L i) :
    cycloRep j (ε (loc i g)) • localCup e z y i h k - localCup e z y i (g*h) k +
      localCup e z y i g (h*k) - localCup e z y i g h =
    -triple e (globalTwo loc hc T ht z) y (loc i g) (loc i h) (loc i k) := by
  have b := DFunLike.congr_fun (localTwo loc hc T ht z i) (g,h)
  change z.val.1 (loc i g,loc i h) +
    (T.act (loc i g) (z.val.2 i h) - z.val.2 i (g*h) + z.val.2 i g) = 0 at b
  have b' := eq_neg_of_add_eq_zero_left b
  unfold localCup
  change _ = -(e.e.pair (z.val.1 (loc i g,loc i h))
    (D.act (loc i g * loc i h) (y.val (loc i k))))
  rw [b',← e.twist,map_mul (loc i) g h,map_mul (loc i) h k,y.property.2]
  simp only [map_mul,LinearEquiv.mul_apply,map_add,map_neg,map_sub,
    AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply]
  abel

#print axioms localCup_differential
end GlobalProof.FF.Lim
end
