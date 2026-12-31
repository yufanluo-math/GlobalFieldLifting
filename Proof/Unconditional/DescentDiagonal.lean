module

public import Unconditional.DescentPoint
public import Unconditional.DescentWindow
public import Unconditional.ExtensionPermutation
public import Unconditional.CurveEuler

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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {S : Finset (FinPrime K)} (ns : S.Nonempty) {V : Type} [Fintype V]
    (a : V → Point K) (inj : Function.Injective (fun i => (a i).v))
    (cover : ∀ v, v ∈ S ↔ ∃ i, (a i).v = v)
    (f : V → Gal(AlgebraicClosure K/K)) (l : ∀ i, D (a i) →* (GlobalProof.FF.places K).group S)
    (hl : ∀ i, Continuous (l i))
    (eq : ∀ i x, l i x = (GlobalProof.FF.places K).proj S (f i * x.val * (f i)⁻¹))
    {χ : (GlobalProof.FF.places K).group S →* ℤ_[p]ˣ} (cχ : Continuous χ)
    (hχ : χ.comp ((GlobalProof.FF.places K).proj S) = NewProof.Local.cyclotomic K (AlgebraicClosure K) p)
    {T B : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)} {j : ℕ}
    (e : FiniteDual T B χ j)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "M₀" => actualModel (K:=K) F
local notation "ι₀" => fun i => Normalize.trace M₀ r (Brauer.invariants M₀) (a i) (f i)

omit [Fintype V] in
include ns cover in
theorem populated : Nonempty V := by
  obtain ⟨v,hv⟩ := ns
  obtain ⟨i,_⟩ := (cover v).mp hv
  exact ⟨i⟩

include c ns inj cover eq cχ hχ in
theorem curve_diag {P : Pair l hl T B} (s : Form l hl ι₀ e P) : Diagonal P := by
  haveI := populated ns a cover
  haveI := Lim.Facts.compact S
  obtain ⟨J,op,one,ht,hb⟩ := trivializing e cχ
  obtain ⟨M,cmp⟩ := Extension.exists_compatible F c ns J op (fixes c χ hχ one)
  obtain ⟨W,hi,_⟩ := cosets J op M.e M.ce M.cs
  haveI := W.fin
  letI := Fintype.ofFinite W.X
  have hmem (x) : W.i x ∈ J := by rw [hi]; exact (M.e x).property
  have le (v : V) (m : ℕ) : AllEuler (D (a v)) ℤ (p^m) := Brauer.local_euler M₀ c (a v) m
  haveI := finite_tuple l hl (fun v => le v 1) (Extension.finite_perm W p) (Extension.kill_perm W p)
  have h := Extension.permutation_bound F c ns M cmp W hi (euler_curve F c) a inj cover f l hl eq
  have step := (bound_iff' l hl (A:=W.ind (trivial _ p)) (n:=p)).mpr h
  have bd := over_bound e l hl W (fun g => ht _ (hmem g)) (fun g => hb _ (hmem g))
    (allEuler_curve F c ns) le step
  let d := overDual e W
  obtain ⟨P',s'⟩ := curve_pair F c r ns a inj cover f l hl eq cχ hχ d
  haveI := finite_tuple l hl (fun v => le v j) d.finiteT d.torsionT
  exact descend s s' (W.sumMap T) (sum_surj W T) (diag_of_bound P' bd)

include c ns inj cover eq cχ hχ e r F in
theorem curve_image :
    Nat.card (loc₂ l hl T).range * Nat.card B.H0 = Nat.card (Tuple₂ l hl T) := by
  haveI := populated ns a cover
  haveI := e.finiteD
  haveI := finite_tuple l hl (fun v => Brauer.local_euler M₀ c (a v) j) e.finiteT e.torsionT
  obtain ⟨P,s⟩ := curve_pair F c r ns a inj cover f l hl eq cχ hχ e
  exact image_order P (curve_diag F c r ns a inj cover f l hl eq cχ hχ e s)

#print axioms curve_diag
#print axioms curve_image
end GlobalProof.FF.Descent
end
