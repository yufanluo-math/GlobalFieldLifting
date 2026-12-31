module

public import Unconditional.ShapiroCurve
public import Unconditional.Reciprocity
public import Unconditional.BrauerBoundLocal
public import Unconditional.BrauerBoundRange

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
set_option Elab.async false
set_option maxRecDepth 15500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 205000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

open NewProof.Selmer.Standard.Compact
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {j : ℕ} {χ : Q →* ℤ_[p]ˣ} (cχ : Continuous χ) {A B : Selmer.Action ℤ Q}
    (e : FiniteDual A B χ j)
local notation "U" => Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cχ j)

def value (x : A.M) (y : B.M) := Unified.digit (p^j) (e.e.pair x y)

omit [IsTopologicalGroup Q] in
theorem read_value (x : A.M) (y : B.M) : embed (p^j) (value e x y) = e.e.pair x y :=
  Unified.embed_digit (by rw [← map_nsmul,e.torsionD,map_zero])

omit [IsTopologicalGroup Q] in
theorem value_g (g : Q) (x : A.M) (y : B.M) :
    value e (A.act g x) (B.act g y) = PadicInt.toZModPow j (χ g).val * value e x y := by
  apply embed_inj
  rw [Unified.embed_twist,read_value,read_value,e.twist]

omit [IsTopologicalGroup Q] in
theorem value_add (x t : A.M) (y : B.M) :
    value e (x+t) y = value e x y + value e t y := by
  apply embed_inj
  rw [map_add,read_value,read_value,read_value,map_add,AddMonoidHom.add_apply]

def with_fixed (y : B.H0) (z : A.Z2) : (U).Z2 := by
  refine ⟨fun g h => value e (z.val g h) y.val,
    z.property.1.comp (fun t => value e t y.val),?_⟩
  intro g h t
  change value e (z.val g h) y.val + value e (z.val (g*h) t) y.val =
    PadicInt.toZModPow j (χ g).val * value e (z.val h t) y.val + value e (z.val g (h*t)) y.val
  rw [← value_add,← value_g,(B.invariant_iff y.val).mp y.property,← value_add,z.property.2]
end

variable {S : Finset (FinPrime K)}
    (L : ∀ a : Point K, LocalModel a) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (c : Cross K p) {j : ℕ} {χ : (GlobalProof.FF.places K).group S →* ℤ_[p]ˣ} (cχ : Continuous χ)
    (eq : χ.comp ((GlobalProof.FF.places K).proj S) = NewProof.Local.cyclotomic K (AlgebraicClosure K) p) {A B : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)}
    (e : FiniteDual A B χ j)
local notation "l" => place (Y) S (fun _ => 1)
local notation "hl" => NewProof.Selmer.Standard.continuous (Y) S (fun _ => 1)

include c eq cχ e in
theorem ortho (recip : Brauer.Reciprocity L r) (hn : S.Nonempty) :
    Brauer.imageLimit l hl A B := by
  classical
  haveI : Nonempty S := hn.to_subtype
  have hχ (v : S) : χ.comp ((l) v) = (ε).comp ((Y).loc v.val) := ff_twist_eq (fun _ => 1) eq v
  have f (v : S) : Finite (A.restrict ((l) v) ((hl) v)).H2 :=
    Nat.finite_of_card_ne_zero (all_local c L v.val j _ e.finiteT e.torsionT).pos2.ne'
  have t (v : S) := Brauer.local_at L r c v.val ((l) v) ((hl) v) (hχ v) e
  refine Brauer.imageLimit_of_sum l hl A B f (fun v => (t v).choose)
    (fun v => (t v).choose_spec.1) ?_
  intro z y
  have hc (v) : v ∈ S ↔ ∃ t : S, (base t.val).v = v :=
    ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨t,he⟩ => he ▸ t.property⟩
  have R := recip S hn S (fun v => base v.val) Subtype.val_injective hc (fun _ => 1) l hl
    (fun _ _ => rfl) χ cχ eq j (with_fixed cχ e y z)
  refine Eq.trans ?_ R
  apply Finset.sum_congr rfl
  intro v _
  rw [(t v).choose_spec.2]
  apply congrArg (Normalize.trace L r (Brauer.invariants L) (base v.val) 1)
  exact funext fun g => funext fun h => (read_value e (z.val ((l) v g) ((l) v h)) y.val).symm

#print axioms ortho
end GlobalProof.FF.Shapiro
end
