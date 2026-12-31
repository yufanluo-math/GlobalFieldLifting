module

public import Unconditional.GlobalCoPair
public import Unconditional.GlobalCyclo
public import Unconditional.GlobalLocal
public import Unconditional.GlobalHigh
public import GlobalProof.FiniteDualityIntegers

@[expose] public section


/-!
# The degree-three result from the degree-two pairing

No Euler formula for compact cohomology is used. The coefficient
embedding is constructed from the finite set of local groups.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open GlobalProof.FF.Normalize
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] (l : ∀ v, L v →* G) (hl : ∀ v, Continuous (l v))
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}
  {A B D E : Selmer.Action ℤ G}

omit [IsTopologicalGroup G] in
theorem action_cont {R : Type} [CommRing R] (T : Selmer.Action R G)
    [TopologicalSpace T.M] [DiscreteTopology T.M] :
    Continuous (fun x : G × T.M => T.act x.1 x.2) :=
  (IsLocallyConstant.iff_continuous _).mp (T.lc_action continuous_fst
    ((IsLocallyConstant.of_discrete (id : T.M → T.M)).comp_continuous continuous_snd))

variable (hc : Continuous ε) [∀ v, CompactSpace (L v)]
  {inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle}
  (laws : ∀ v, LocalTate (L v) ℤ (ε.comp (l v)) (inv v))
  (localE : ∀ v, AllEuler (L v) ℤ (p^j))

omit [IsTopologicalGroup G] in
include laws hc localE in
theorem efface_at (a : FiniteDual A D ε j) (b : FiniteDual B E ε j)
    (i : A.Hom B) (inj : Function.Injective i.map) (eff : Effaces l ε j i) :
    ∀ v x, h2 (Cone.atHom l hl i v) x = 0 := by
  intro v
  let a' := localDual a (l v) (hl v) _ rfl
  let b' := localDual b (l v) (hl v) _ rfl
  exact local_zero (laws v) (localE v) a' b' (Cone.atHom l hl i v)
    (hc.comp (hl v)) inj (tr_inv_zero a' b' _ (eff v))

variable [Fintype V] [Nonempty V] [CompactSpace G]
  (large : LargeCharacter l ε)
  (eul : ∀ m : ℕ, AllEuler G ℤ (p^m))
  (dual2 : AdditiveCups l hl inv ℤ ε)

include laws hc localE large eul dual2 in
theorem degree_three (a : FiniteDual A D ε j)
    [TopologicalSpace A.M] [DiscreteTopology A.M]
    (ha : Continuous (fun t : G × A.M => A.act t.1 t.2)) :
    Nonempty (compactH3 l hl A ha ≃+ Char D.H0) := by
  haveI := a.finiteT
  haveI := a.finiteD
  obtain ⟨B,i,fin,k,inj,eff⟩ := cyclo_efface A l hc large a.torsionT
  let C := cok i
  let r := proj i
  let b := dualPair B k fin hc
  let c := dualPair C (kill_cok i _ k) (quotientFinite i) hc
  let h := quotientExact i inj
  let h' := tr_exact a b c i r h
  haveI := (eul j _ c.finiteD c.torsionD).fin1
  let : TopologicalSpace B.M := ⊥
  let : DiscreteTopology B.M := ⟨rfl⟩
  let : TopologicalSpace C.M := ⊥
  let : DiscreteTopology C.M := ⟨rfl⟩
  have hb := action_cont B
  have hd := action_cont C
  obtain ⟨P⟩ := dual2 B _ j b hb
  obtain ⟨Q⟩ := dual2 C _ j c hd
  have hv : IntVanish G p := by
    intro T m finT kT _ _ ht
    exact (eul m).vanish T finT kT ht
  have high : H3Injective l hl A ha := fun z hz _ =>
    hv A j a.finiteT a.torsionT ha z hz
  have zi : ∀ z, (tr a b i).h0 z = 0 := by
    refine tr_inv_zero a b i ?_
    intro x
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨g,hg,y,hy⟩ := eff v x
    exact ⟨l v g,hg,y,hy⟩
  exact Cone.compact_pair (l := l) (hl := hl) (ha := ha) (hb := hb) (hd := hd)
    (hc := hc) (high := int_vanish hv) (b := b) (c := c) (inv := inv) (P := P) (Q := Q)
    (adj := tr_ev b c r) (h := h) (h' := h') high
    (efface_at l hl hc laws localE a b i inj eff) zi

#print axioms degree_three
end GlobalProof.FF.GlobalLong
end
