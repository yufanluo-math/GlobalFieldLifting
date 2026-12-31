module

public import Unconditional.BrauerInput
public import Unconditional.BrauerProcyclic
public import GlobalProof.LocalClosureActual

@[expose] public section


/-! Traces of scalar coboundaries vanish. No normalization of the
representative is needed. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number NewProof.Selmer NewProof.Selmer.Standard
open NewProof.Temporary.PT
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include c in
theorem trace_boundary (a : Point K) (j : ℕ) (w : D a → D a → ZMod (p^j))
    (hw : Coboundary ((digits j ε).comp (D a).subtype) w) :
    Normalize.trace (actualModel k₀) r (invariants (actualModel k₀)) a 1
      (fun g h => embed (p^j) (w g h)) = 0 := by
  let M := actualModel k₀ a
  let C := M.comparison
  let : NeZero ((p^j : ℕ) : M.E) := ⟨sep_ne C c j⟩
  obtain ⟨ζ,hζ,_⟩ := C.local_root (residue_ne C c j) (r.primitive j).pow_eq_one
  let ψ := (NewProof.Local.cycloDigits K (AlgebraicClosure K) p j).comp (D a).subtype
  have lc : IsLocallyConstant ψ := (NewProof.Local.cyclo_lc j).comp_continuous
    (show Continuous (D a).subtype from continuous_subtype_val)
  have mem : w ∈ scalarCycles ψ := by
    obtain ⟨f,hf,eq⟩ := hw
    rw [show w = fun x y => (ψ x).val * f y - f (x*y) + f x from
      funext (fun x => funext (eq x))]
    exact ⟨continuous_delta lc f hf,closed_delta f⟩
  let z : scalarCycles ψ := ⟨w,mem⟩
  have hz : (scalarBoundaries ψ).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
  have he := coordinate C c r hζ.symm (inv M.F M.E) z
  change _ = Normalize.trace (actualModel k₀) r (invariants (actualModel k₀)) a 1
    (fun g h => embed (p^j) (w g h)) at he
  unfold ψ at hz
  exact he.symm.trans (by rw [hz,map_zero,map_zero])

#print axioms trace_boundary
end GlobalProof.FF.Brauer
end
