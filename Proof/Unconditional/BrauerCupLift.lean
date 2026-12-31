module

public import Unconditional.BrauerCupBoundary
public import Unconditional.BrauerCharacterLift

@[expose] public section


/-! Descent of the compact cup product to cohomology in both arguments. -/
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

theorem add_left (x z : Z) (y : B.cycles) :
    product cε e (x+z) y = product cε e x y + product cε e z y := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    exact DFunLike.congr_fun (map_add (P) (x.val.1 (g,h)) (z.val.1 (g,h))) (B.act (g*h) (y.val k))
  · funext i
    apply ContinuousMap.ext
    rintro ⟨g,h⟩
    exact DFunLike.congr_fun (map_add (P) (x.val.2 i g) (z.val.2 i g))
      (B.act (loc i g) (y.val (loc i h)))

theorem add_right (z : Z) (y w : B.cycles) :
    product cε e z (y+w) = product cε e z y + product cε e z w := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    exact map_add ((P (z.val.1 (g,h))).comp (B.act (g*h)).toLinearMap.toAddMonoidHom)
      (y.val k) (w.val k)
  · funext i
    apply ContinuousMap.ext
    rintro ⟨g,h⟩
    exact map_add ((P (z.val.2 i g)).comp (B.act (loc i g)).toLinearMap.toAddMonoidHom)
      (y.val (loc i h)) (w.val (loc i h))

theorem lift_pair (tr : H3 loc hc U cu →+ RationalCircle) :
    ∃ t : compactH2 loc hc T ht →+ B.H1 →+ RationalCircle,
      ∀ z : Z, ∀ y : B.cycles, t ((cl₂) z) (B.cl y) =
        tr ((δ).range.mkQ (product cε e z y)) := by
  let f (x : Z) (y : B.cycles) := tr ((δ).range.mkQ (product cε e x y))
  let b : Z →+ B.cycles →+ RationalCircle :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (f x)
      (by intro y w; unfold f; rw [add_right,map_add,map_add])) (by
        intro x z
        apply AddMonoidHom.ext
        intro y
        change f (x+z) y = f x y + f z y
        unfold f
        rw [add_left,map_add,map_add])
  refine pairing_lift (cl₂).toAddMonoidHom B.d.range.mkQ.toAddMonoidHom
    (bd).range.mkQ_surjective B.d.range.mkQ_surjective b ?_ ?_
  · intro x hx y
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    change tr ((δ).range.mkQ (product cε e ((bd) a) y)) = 0
    rw [left_boundary,map_zero]
  · intro y hy x
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    change tr ((δ).range.mkQ (product cε e x (B.d a))) = 0
    rw [right_boundary,map_zero]

theorem data_of_trace [Fintype V]
    (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)
    (tr : H3 loc hc U cu →+ RationalCircle)
    (hs : ∀ x : cycles loc hc U cu, x.val.1 = 0 →
      tr ((δ).range.mkQ x) = ∑ i, inv i (fun g h => embed (p^j) (x.val.2 i (g,h)))) :
    Nonempty (CupData loc hc inv T B ht cε e) := by
  obtain ⟨t,ht⟩ := lift_pair (loc:=loc) (hc:=hc) (ht:=ht) cε e tr
  exact ⟨⟨tr,hs,t,ht⟩⟩

#print axioms lift_pair
#print axioms data_of_trace
end GlobalProof.FF.Brauer.Cup
end
