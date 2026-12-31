module

public import Unconditional.DescentCharacter

@[expose] public section



noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
open GlobalProof.FF.Shapiro LiftingAudit.FiniteSelmerExactCount
attribute [local instance 2500] Submodule.module
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {V : Type} {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
     

variable [Fintype V] (inv : ∀ i, (H i → H i → RationalCircle) → RationalCircle)
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ}
    {T B T' B' : Selmer.Action ℤ Q}

abbrev Reps (T : Selmer.Action ℤ Q) := ∀ i, (atLocal l hl T i).Z2

def classes (T : Selmer.Action ℤ Q) (u : Reps l hl T) : Tuple₂ l hl T :=
  fun i => class2 _ (u i)

def Form (e : FiniteDual T B χ j) (P : Pair l hl T B) : Prop :=
  ∀ u : Reps l hl T, ∀ y : Invs l hl B,
    P.t (classes l hl T u) y = ∑ i, inv i (fun g h => e.e.pair ((u i).val g h) (y i).val)

omit [IsTopologicalGroup Q] [Fintype V] in
theorem classes_onto (T : Selmer.Action ℤ Q) : Function.Surjective (classes l hl T) := by
  intro x
  choose u hu using fun i => (atLocal l hl T i).d1.range.mkQ_surjective (x i)
  exact ⟨u,funext hu⟩

def changeInv (i : B.Hom B') (y : Invs l hl B) : Invs l hl B' := fun w =>
  ⟨i.map (y w).val,((atLocal l hl B' w).invariant_iff _).mpr (fun g =>
    (i.equiv (l w g) (y w).val).symm.trans
    (congrArg i.map (((atLocal l hl B w).invariant_iff _).mp (y w).property g)))⟩

omit [Fintype V] [IsTopologicalGroup Q] [∀ i, IsTopologicalGroup (H i)] in
theorem descend_inv [Nonempty V] (i : B.Hom B') (hi : Function.Injective i.map)
    (y : Invs l hl B) (z : B'.H0) (hz : rest l hl B' z = changeInv l hl i y) :
    ∃ t, rest l hl B t = y := by
  let w := Classical.arbitrary V
  have h (v : V) : z.val = i.map (y v).val := congrArg Subtype.val (congrFun hz v)
  have ht : (y w).val ∈ B.H0 := by
    apply (B.invariant_iff _).mpr
    intro g
    apply hi
    rw [i.equiv,← h,(B'.invariant_iff z.val).mp z.property]
  exact ⟨⟨(y w).val,ht⟩,funext fun v => Subtype.ext (hi ((h w).symm.trans (h v)))⟩

omit [∀ i, IsTopologicalGroup (H i)] [IsTopologicalGroup Q] [Fintype V] in
theorem tr_injective (e : FiniteDual T B χ j) (e' : FiniteDual T' B' χ j)
    (u : T'.Hom T) (hu : Function.Surjective u.map) :
    Function.Injective (tr e' e u).map := by
  intro x y h
  apply e.perfect.1
  apply AddMonoidHom.ext
  intro t
  obtain ⟨t,rfl⟩ := hu t
  change e.e.pair (u.map t) x = e.e.pair (u.map t) y
  rw [← tr_ev e' e u,← tr_ev e' e u,h]

variable {l hl inv}
theorem natural {e : FiniteDual T B χ j} {e' : FiniteDual T' B' χ j}
    {P : Pair l hl T B} {P' : Pair l hl T' B'}
    (f : Form l hl inv e P) (f' : Form l hl inv e' P') (u : T'.Hom T)
    (x : Tuple₂ l hl T') (y : Invs l hl B) :
    P'.t x (changeInv l hl (tr e' e u) y) = P.t (localMap l hl u x) y := by
  obtain ⟨z,rfl⟩ := classes_onto l hl T' x
  let w : Reps l hl T := fun i => z2 (u.localize (l i) (hl i)) (z i)
  have h : localMap l hl u (classes l hl T' z) = classes l hl T w := rfl
  rw [h,f,f']
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (inv i) (funext fun g => funext fun t =>
    tr_ev e' e u ((z i).val g t) (y i).val)

theorem descend [Nonempty V] {e : FiniteDual T B χ j} {e' : FiniteDual T' B' χ j}
    {P : Pair l hl T B} {P' : Pair l hl T' B'}
    (f : Form l hl inv e P) (f' : Form l hl inv e' P') (u : T'.Hom T)
    (hu : Function.Surjective u.map) (d : Diagonal P') : Diagonal P := by
  intro y hy
  obtain ⟨z,hz⟩ := d (changeInv l hl (tr e' e u) y) (fun x => by
    rw [natural f f' u,square]
    exact hy _)
  exact descend_inv l hl _ (tr_injective e e' u hu) y z hz

#print axioms descend
end GlobalProof.FF.Descent
end
