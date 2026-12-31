module

public import NewProof.TemporaryLiterature

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Basic arithmetic inputs for §5.1

The splitting test on a finite quotient is a consequence of the
unramified local uniqueness statement. This version of the input
theorem uses neither a moving lemma nor the arithmetic hypothesis
for any other finite quotient.
-/
noncomputable section
namespace NewProof.Temporary
open Moving Inertia
variable {G P B Γ M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Finite Γ]
    [DecidableEq P] {X : Sites G P B} {r : B} {p m : ℕ} {inv : Invariants X p}
    {S : Finset P} {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ}

omit [DecidableEq P] in
theorem split_of_free (free : UnramifiedFree X r) (hc : IsLocallyConstant σ)
    (hu : ∀ g ∈ X.inertia r, σ g = 1) (hf : σ (X.φ r) = 1) :
    X.Split σ.ker r := by
  let F := σ.comp (X.decomp r).subtype
  have h : F = 1 := free.unique Γ F 1 (hc.comp_continuous continuous_subtype_val)
    (IsLocallyConstant.const 1) (fun x hx => hu x hx) (fun _ _ => rfl) hf
  intro g hg
  exact DFunLike.congr_fun h ⟨g,hg⟩

variable [Fact p.Prime] [AddCommGroup M] [Module (ZMod p) M] [Finite M]

theorem inputs_basic (cover : Chebotarev X) (ram : InertiaFacts X p S)
    (norm : P → ℕ) (tame : ∀ r, X.prime r ∉ S → Mixed.PrimeData X r p (norm (X.prime r)))
    (hn : ∀ r, X.prime r ∉ S → σ (X.φ r) = 1 → (norm (X.prime r) : ZMod p) = 1)
    (hn₄ : ∀ r, X.prime r ∉ S → σ (X.φ r) = 1 → p = 2 →
      (norm (X.prime r) : ZMod 4) = 1)
    (hc : IsLocallyConstant σ) (hs : X.Supported S σ)
    (loc : ScalarTheory X S (χ.comp σ) inv) (dual : CompactDuality X S (χ.comp σ) inv)
    (ρ : Γ →* (M ≃ₗ[ZMod p] M)) : Nonempty (Inputs X σ ρ χ inv S) := by
  have fr (r) (h : X.prime r ∉ S) := (loc.scalar r h).choose_spec.free
  have sp (r) (h : X.Split σ.ker r) : X.Split (χ.comp σ).ker r := by
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (h hg),map_one]
  refine ⟨cover,hc,fun r hr => split_of_free (fr r hr) hc (hs r hr),ram,fr,?_,?_,?_⟩
  · intro r hr h
    exact (loc.split hr (sp r h) (tame r hr) ⟨1,(pow_one _).symm⟩
      (hn r hr (h (X.φmem r))) (fun _ => hn₄ r hr (h (X.φmem r)))).some
  · exact fun r hr h => loc.unram r hr (sp r h)
  · intro L _ t dt inc
    exact (dual Γ M σ χ ρ L t hc rfl dt inc (fun b hb => hs b (fun e => hb (inc e)))).some

#print axioms inputs_basic
end NewProof.Temporary
end
