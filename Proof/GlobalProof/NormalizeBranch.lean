module

public import GlobalProof.NormalizeRoots
public import GlobalProof.NormalizeKummer
public import GlobalProof.NormalizeDegree
public import GlobalProof.LocalFrameNormalized

@[expose] public section


/-!
# The same invariant for all branches at a fixed prolongation

All branches at this point have the same tame element and their Frobenius
lifts differ by integral powers of that element. The integer z is quantified
only after choosing the local invariant and the degree coordinate.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E]
  {m : ℕ} [NeZero m]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a : Point K}
  (C : LocalComparison a F E) (c : Cross K p)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε[" j "]" => NewProof.Local.cycloDigits K (AlgebraicClosure K) p j
variable (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)

variable (F₀ : Type) [Field F₀] [Finite F₀]
  [Algebra (RatFunc F₀) K] [FunctionField F₀ K]

lemma tameRoot (M : Frame K) (j : ℕ) {ζ : E} (hz : C.j ζ = C.B (r.val j))
    (hc : C.Normalized r (M.τ a)) :
    ∃ u : Eˣ, (∀ g : Gal(E/F), g • (u^(p^j)) = u^(p^j)) ∧
      order F (u^(p^j)) = 1 ∧
      (C.e.symm (M.τ a) • u) / u = (roots (primitive C r hz) 1).toMul := by
  obtain ⟨π,hπ,h⟩ := hc
  obtain ⟨b,hb,ht⟩ := h j
  have hb' : b ≠ 0 := by
    intro e
    rw [e,zero_pow (NeZero.ne _)] at hb
    exact hπ.ne_zero (Subtype.ext ((map_eq_zero_iff _ (algebraMap F E).injective).mp hb.symm))
  let u := Units.mk0 b hb'
  have hv : (u^(p^j)).val = algebraMap F E (π:F) := (Units.val_pow_eq_pow_val _ _).trans hb
  refine ⟨u,?_,?_,?_⟩
  · intro g
    apply Units.ext
    change g (u^(p^j)).val = _
    rw [hv,g.commutes]
  · rw [order,fromFixed_eq F _ hv,ord_uniformizer hπ]
  · apply Units.ext
    rw [Units.val_div_eq_div_val,roots_one]
    change C.e.symm (M.τ a) b / b = ζ
    apply C.j.injective
    change C.j (C.e.symm (M.τ a) b / b) = C.j ζ
    rw [map_div₀,ht,hz,mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hb')]

local notation "A[" j "]" => ZMod (p^j)
local notation "ω[" j "]" => MonoidHom.comp (ε[j]) (Subgroup.subtype (D a))
include c F₀ in
theorem at_branch (M : Frame K) (j : ℕ)
    (ν : BrauerAt F E →+ RationalCircle)
    (inj : Function.Injective ν) (norm : Cyclic ν (p^j))
    (hc : C.Normalized r (M.τ a)) :
    ∃ J : scalarH2 (ω[j]) →ₗ[A[j]] A[j], Function.Injective J ∧
      (∀ s : scalarCycles (ω[j]), embed (p^j) (J ((scalarBoundaries _).mkQ s)) =
        traceAt C r ν 1 (fun g h => embed (p^j) (s.val g h))) ∧
      ∃ u : D a → A[j], (∀ z, u (M.shiftFrob a z) = 1) ∧ (∀ x ∈ I a, u x = 0) ∧
      ∀ inv : (D a → D a → A[j]) → A[j],
        (∀ s : scalarCycles (ω[j]), inv s.val = J ((scalarBoundaries _).mkQ s)) →
          Nonempty (Diagonal.Kummer Eˣ (M.τ a) (ω[j]) u inv) := by
  let : NeZero ((p^j : ℕ) : E) := ⟨sep_ne C c j⟩
  have hm := residue_ne C c j
  obtain ⟨ζ,hζ,_⟩ := C.local_root hm (r.primitive j).pow_eq_one
  let q := localRoot C r c hζ.symm
  refine ⟨q.invariant ν,q.invariant_injective inj,coordinate C c r hζ.symm ν,
    q.localDegree,fun z => deg_frob F _ (shifted_degree C F₀ M z),
    fun x hx => deg_zero F _ (inertia_degree C F₀ x hx),?_⟩
  intro inv hi
  obtain ⟨u,hu,hv,ht⟩ := tameRoot C r M j hζ.symm hc
  have lc : IsLocallyConstant (ω[j]) :=
    (NewProof.Local.cyclo_lc j).comp_continuous
      (show Continuous (D a).subtype from continuous_subtype_val)
  exact q.kummer norm hi lc (M.τ a) (inertia_degree C F₀ _ (M.mem a)) hm u hu hv ht

#print axioms at_branch
end GlobalProof.FF.Normalize
end
