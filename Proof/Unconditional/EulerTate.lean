module

public import Unconditional.EulerComparison
public import Unconditional.EulerTateTransfer
public import Unconditional.EulerTateIso
public import Unconditional.BrauerCup
public import Unconditional.BrauerGlobal

@[expose] public section


/-!
# Local Tate duality for the arithmetic trace

At every finite prime take the Brauer invariant with the normalization
fixed by the unramified rule. The local Tate pairing on continuous
cohomology agrees on representatives with this trace of the cup product.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open ValuativeRel GroundTheory.ProfCoh CategoryTheory NewProof.Selmer NewProof.Selmer.Standard
attribute [local instance 2000] Rep.hV2
set_option maxRecDepth 13000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option Elab.async false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

theorem localTate (v : FinPrime K) (T B : NewProof.Selmer.Action ℤ (localGroup v)) (j : ℕ)
    (e : FiniteDual T B ((ε).comp ((Y).loc v)) j) (hp : residueChar v ≠ p)
    (hu : IsUnit (Nat.card T.M : v.val))
    (hi : Lim.IsCartier r e (MonoidHom.id (localGroup v)) ((Y).loc v)) :
    ∃ t : T.H1 →+ B.H1 →+ RationalCircle, Function.Injective t.flip ∧
      ∀ (x : T.cycles) (y : B.cycles),
        t (T.cl x) (B.cl y) = Normalize.trace L r (Brauer.invariants L) (base v) 1 (cup e x y) := by
  let M := L (base v)
  let C := M.comparison
  let A := rep T C.e C.he
  let D' := rep B C.e C.he
  let : Finite (rep T C.e C.he) := e.finiteT
  have hc : (Nat.card A : M.F) ≠ 0 := natCast_ne_zero_of_residueField (residue_ne M hu)
  obtain ⟨φ,ev⟩ := localIso C r e hp hi
  obtain ⟨t,inj,ht⟩ := tateTransfer A D' hc
    (one T C.e C.he C.continuous_symm) (one B C.e C.he C.continuous_symm) φ
  refine ⟨t,inj,?_⟩
  intro x y
  exact (ht (T.cl x) (B.cl y)).trans (Brauer.local_cup C r e φ.hom ev x y)

#print axioms localTate
end GlobalProof.FF.Euler
end
