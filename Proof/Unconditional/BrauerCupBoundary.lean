module

public import Unconditional.BrauerCupLeibniz

@[expose] public section


/-! Compact cup products with principal cocycles in either argument. -/
noncomputable section
namespace GlobalProof.FF.Brauer.Cup
open GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 10700
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 128000

variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)]
  {loc : ∀ i, L i →* Q} {hc : ∀ i, Continuous (loc i)}
  {T B : Action R Q} [TopologicalSpace T.M] [DiscreteTopology T.M]
  {ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)}
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
variable (cε : Continuous ε) (e : FiniteDual T B ε j)
local notation "Z" => CompactZ2 R Q T.M V L loc hc T.act ht
local notation "bd" => boundary R Q T.M V L loc hc T.act ht
local notation "cl₂" => ConeClass.cl R Q T.M V L loc hc T.act ht
local notation "A" => ZMod (p^j)
local notation "U" => Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cε j)
local notation "cu" => Unified.primal_continuous (Unified.unitRep (p^j)) (ff_digits_lc cε j)
local notation "δ" => delta loc hc U cu
local notation "P" => coeff e

theorem left_boundary (a : CompactOne Q T.M V) (y : B.cycles) :
    (δ).range.mkQ (product cε e ((bd) a) y) = 0 := by
  have lc : IsLocallyConstant a.1 := (IsLocallyConstant.iff_continuous _).mpr a.1.continuous
  let u : C2 Q A := ⟨fun s => P (a.1 s.1) (B.act s.1 (y.val s.2)),
    (((lc.comp_continuous continuous_fst).prodMk
      (B.lc_action continuous_fst (y.property.1.comp_continuous continuous_snd))).comp
        (fun z => P z.1 z.2)).continuous⟩
  let v : ∀ i, C1 (L i) A := fun i => ⟨fun g => P (a.2 i) (y.val (loc i g)),
    ((y.property.1.comp_continuous (hc i)).comp (P (a.2 i))).continuous⟩
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(u,v),?_⟩
  apply Subtype.ext
  rw [delta_formula]
  apply Prod.ext
  · apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    exact global_left e a.1 y g h k
  · funext i
    apply ContinuousMap.ext
    rintro ⟨g,h⟩
    change -P (a.1 (loc i g)) (B.act (loc i g) (y.val (loc i h))) -
      (PadicInt.toZModPow j (ε (loc i g)).val * P (a.2 i) (y.val (loc i h)) -
        P (a.2 i) (y.val (loc i (g*h))) + P (a.2 i) (y.val (loc i g))) = _
    rw [map_mul (loc i)]
    exact local_left e (a.2 i) (a.1 (loc i g)) y _ _

theorem right_boundary (z : Z) (b : B.M) :
    (δ).range.mkQ (product cε e z (B.d b)) = 0 := by
  have lc : IsLocallyConstant z.val.1 :=
    (IsLocallyConstant.iff_continuous _).mpr z.val.1.continuous
  have ll (i : V) : IsLocallyConstant (z.val.2 i) :=
    (IsLocallyConstant.iff_continuous _).mpr (z.val.2 i).continuous
  let u : C2 Q A := ⟨fun s => P (z.val.1 s) (B.act (s.1*s.2) b),
    ((lc.prodMk ((B.lc b).comp_continuous continuous_mul)).comp
      (fun t => P t.1 t.2)).continuous⟩
  let v : ∀ i, C1 (L i) A := fun i => ⟨fun g => P (z.val.2 i g) (B.act (loc i g) b),
    (((ll i).prodMk ((B.lc b).comp_continuous (hc i))).comp (fun t => P t.1 t.2)).continuous⟩
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(u,v),?_⟩
  apply Subtype.ext
  rw [delta_formula]
  apply Prod.ext
  · apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    exact global_right e (globalTwo loc hc T ht z) b g h k
  · funext i
    apply ContinuousMap.ext
    rintro ⟨g,h⟩
    change -P (z.val.1 (loc i g,loc i h)) (B.act (loc i g * loc i h) b) -
      (PadicInt.toZModPow j (ε (loc i g)).val * P (z.val.2 i h) (B.act (loc i h) b) -
        P (z.val.2 i (g*h)) (B.act (loc i (g*h)) b) + P (z.val.2 i g) (B.act (loc i g) b)) = _
    rw [map_mul (loc i)]
    exact local_right e _ _ _ _ b (loc i g) (loc i h)
      (DFunLike.congr_fun (Compact.localTwo loc hc T ht z i) (g,h))

#print axioms left_boundary
#print axioms right_boundary
end GlobalProof.FF.Brauer.Cup
end
