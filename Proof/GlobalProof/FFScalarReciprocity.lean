module

public import GlobalProof.FFScalarQuotient

@[expose] public section


/-!
# The scalar reciprocity formula on every nonempty finite support

Apply the trace identity for the zero pair of classes, with an arbitrary
global scalar two-cocycle as a primitive of their zero cup product.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Selmer NewProof.Selmer.Unified NewProof.Selmer.Standard
open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Moving.Number
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {p j : ℕ} [Fact p.Prime]
section
variable {R Q V : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V]
  {loc : ∀ i, L i →* Q} {hc : ∀ i, Continuous (loc i)}
  {inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle}
  {T D : Action R Q} [TopologicalSpace T.M] [DiscreteTopology T.M]
  {ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)}
  {ε : Q →* ℤ_[p]ˣ} {e : FiniteDual T D ε j}

theorem CupPair.reciprocity (W : CupPair loc hc inv T D ht e)
    (a : Q → Q → RationalCircle) (lc : IsLocallyConstant (Function.uncurry a))
    (tors : ∀ g h, p^j • a g h = 0)
    (da : ∀ g h k, cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h = 0) :
    ∑ i, inv i (fun g h => a (loc i g) (loc i h)) = 0 := by
  have h := W.trace 0 0 a lc tors (by
    intro g h k
    rw [da]
    exact (map_zero (e.e.pair.flip _)).symm)
  rw [map_zero,map_zero,AddMonoidHom.zero_apply] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (inv i)
  funext g k
  change _ = _ + e.e.pair 0 _
  rw [map_zero,AddMonoidHom.zero_apply,add_zero]
end

variable {K : Type} [Field K] {ν : Invariant K} {M : Frame K}
  (T : Transitive K) (c : Cross K p)
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "X" => M.sites
local notation "Y" => GlobalProof.FF.places K
local notation "ε₀" => NewProof.Local.cycloDigits K (AlgebraicClosure K) p j
local notation "A" => ZMod (p^j)

include c T in
theorem Common.sum_zero (h : Common p ν A) (J : ScalarInvariants M.sites ε₀)
    (co : Coordinates M ν J) (z : scalarCycles ε₀)
    {S : Finset (FinPrime K)} (hn : S.Nonempty)
    (hs : Inertia.Supported₂ M.sites S z.val)
    (t : S → Branch K) (ht : ∀ i, M.sites.prime (t i) = i.val) :
    ∑ i, J (t i) ((scalarBoundaries _).mkQ
      (restrictCycles ε₀ (M.sites.decomp (t i)).subtype continuous_subtype_val z)) = 0 := by
  let H := M.byInertia T S
  let θ := quotientCyclo c S
  let σ := digits j θ
  let π := (Y).proj S
  have lc : IsLocallyConstant σ := fun U =>
    H.quotient.isCoinducing.isOpen_preimage.mp (NewProof.Local.cyclo_lc j U)
  obtain ⟨b,hb,eb⟩ := H.supported₂.mp ⟨z.property.1,hs⟩
  have db (g h k : (Y).group S) :
      cycloRep j (θ g) • embed (p^j) (b h k) - embed (p^j) (b (g*h) k) +
        embed (p^j) (b g (h*k)) - embed (p^j) (b g h) = 0 := by
    obtain ⟨x,rfl⟩ := H.quotient.surjective g
    obtain ⟨y,rfl⟩ := H.quotient.surjective h
    obtain ⟨w,rfl⟩ := H.quotient.surjective k
    rw [← embed_twist,← map_sub,← map_add,← map_sub,← map_mul,← map_mul,← eb,← eb,← eb,← eb]
    exact (congrArg (embed (p^j)) (z.property.2 x y w)).trans (map_zero _)
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let l := placeMap X t π
  have cl : ∀ i, Continuous (l i) := fun _ => H.quotient.continuous.comp continuous_subtype_val
  have inj : Function.Injective (fun i => (t i).1.v) := by
    intro i k e
    exact Subtype.ext ((ht i).symm.trans (e.trans (ht k)))
  have cover (v : FinPrime K) : v ∈ S ↔ ∃ i, (t i).1.v = v := by
    refine ⟨fun hv => ⟨⟨v,hv⟩,ht _⟩,?_⟩
    rintro ⟨i,rfl⟩
    rw [show (t i).1.v = i.val from ht i]
    exact i.property
  obtain ⟨W⟩ := h.cup S hn S (fun i => (t i).1) inj cover (fun _ => 1)
    l cl (by intro i x; rw [one_mul,inv_one,mul_one]; rfl) θ rfl
    (primal (unitRep (p^j)) lc) (cartier σ (unitRep (p^j)) (MonoidHom.id _) lc) j
    (twistedDual (unitRep (p^j)) (MonoidHom.id _) lc θ (fun _ => rfl))
    (continuousAction (unitRep (p^j)) lc)
  have w := W.reciprocity (fun g h => embed (p^j) (b g h)) (hb.comp (embed (p^j)))
    (fun _ _ => embed_zero _) db
  apply embed_inj (p^j)
  rw [map_zero,map_sum]
  refine Eq.trans ?_ w
  apply Finset.sum_congr rfl
  intro i _
  rw [co (t i)]
  apply congrArg (ν (t i).1 1)
  funext g k
  exact congrArg (embed (p^j)) (eb g k)

#print axioms CupPair.reciprocity
#print axioms Common.sum_zero
end GlobalProof.FF.Scalar
end
