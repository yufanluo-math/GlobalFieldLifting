module

public import NewProof.IntegralWindow
public import NewProof.SelmerFixed

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The fixed action used to impose local conditions on every successor. -/

noncomputable section
namespace NewProof.Selmer.Support
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
    [Group G] [TopologicalSpace G]
    {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
    {π : R} {N W m : ℕ} {S : Support π I G L}

def fixedAction (seed : S.Stage N) (hloc : ∀ v, Continuous (S.loc v))
    (le : W ≤ N) : Family π I G L W :=
  ⟨S.loc, hloc, (red π le).comp seed.P, seed.lc.comp (red π le)⟩

variable [TopologicalSpace R]

/-- The only topological data required of the integral markings. -/
structure ContinuousData (S : Support π I G L) : Prop where
  loc : ∀ v, Continuous (S.loc v)
  δ : Continuous S.δ
  family : ∀ v, ∀ σ ∈ S.family v, Continuous σ

def marking (P : S.Stage m) (v : V) : L v →* GL I R := (P.mark v).choose

def integralProblem (top : ContinuousData S) (P : S.Stage m) : Integral π I G L m where
  loc := S.loc
  hloc := top.loc
  ρ := P.P
  δ := S.δ
  σ := marking P
  cρ := P.lc
  cδ := top.δ
  cσ v := top.family v _ (P.mark v).choose_spec.1
  det g := (P.det g).symm
  lifts v x := ((P.mark v).choose_spec.2 x).symm
  fixed v := S.det v _ (P.mark v).choose_spec.1

variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]

/-- The upper lifting problem uses one and the same F for every m.
Its action identity is obtained by reducing the protected congruence. -/
def upperProblem (top : ContinuousData S) (adic : IsAdic (principalAdicIdeal π))
    (seed : S.Stage N) (P : S.Stage m) {hm : W ≤ m} {hn : W ≤ N}
    (h : agree P seed hm hn) : (fixedAction seed top.loc hn).Problem m :=
  let d := (integralProblem top P).problem adic hm
  { width := hm
    P := d.P
    δ := d.δ
    σ := d.σ
    cP := d.cP
    cδ := d.cδ
    cσ := d.cσ
    act := h
    det := d.det
    localP := d.localP
    localδ := d.localδ }

#print axioms upperProblem
end NewProof.Selmer.Support
