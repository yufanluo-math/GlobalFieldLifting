module

public import Unconditional.BrauerGeoFinite

@[expose] public section


/-! The geometric splitting is already defined on the kernel of a
finite constant-field character. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize Filter Topology
set_option maxRecDepth 7500
set_option maxHeartbeats 730000
set_option Elab.async false
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem unit_lc (x : Ωˣ) : IsLocallyConstant (fun g : Γ => action K Ω g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(gal_eval_lc K x.val).eventually_eq g] with h he
  exact Units.ext he

theorem split_open (z : brauerCycles K Ω) (f : Γ → Ωˣ) (hf : IsLocallyConstant f) :
    IsOpen {p : Γ × Γ | z.val p.1 p.2 = action K Ω p.1 (f p.2) / f (p.1*p.2) * f p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨g,h⟩ hg
  change z.val g h = action K Ω g (f h) / f (g*h) * f g at hg
  filter_upwards [z.property.1.eventually_eq (g,h),
    (hf.comp_continuous continuous_fst).eventually_eq (g,h),
    (hf.comp_continuous continuous_snd).eventually_eq (g,h),
    (hf.comp_continuous continuous_mul).eventually_eq (g,h),
    ((unit_lc (f h)).comp_continuous continuous_fst).eventually_eq (g,h)]
    with p hz h₁ h₂ h₃ h₄
  change z.val p.1 p.2 = z.val g h at hz
  change f p.1 = f g at h₁
  change f p.2 = f h at h₂
  change f (p.1*p.2) = f (g*h) at h₃
  change action K Ω p.1 (f h) = action K Ω g (f h) at h₄
  rw [hz,h₁,h₂,h₃,h₄,hg]

variable (k : Type) [Field k] [Finite k] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]

theorem finite_split (geo : GeoSplit k K) (z : brauerCycles K Ω)
    (hz : ∀ g h, IsAlgebraic k (z.val g h).val) :
    ∃ (m : ℕ) (_ : NeZero m) (b : Γ → Ωˣ), IsLocallyConstant b ∧
      (∀ g, IsSeparable K (b g).val) ∧
      ∀ g h : Γ, (constant_character k K m).choose g = 1 →
        (constant_character k K m).choose h = 1 →
        z.val g h = action K Ω g (b h) / b (g*h) * b g := by
  letI : CompactSpace Γ := ag_compact K
  letI : TotallyDisconnectedSpace Γ := ag_totallyDisconnected K
  obtain ⟨u,hu,hs,he⟩ := geo z hz
  obtain ⟨b,hb,hu',hr⟩ := extend_lc (geometric_closed k K) u hu
  obtain ⟨s,h⟩ := finite_test k K _ (split_open z b hb) (fun g h => by
    change z.val g.val h.val = action K Ω g.val (b h.val) / b (g*h).val * b g.val
    rw [hu',hu',hu']
    exact he g h)
  obtain ⟨m,hm,hf⟩ := fixes_finite k K s
  refine ⟨m,hm,b,hb,?_,fun g t hg ht => h g t (hf g hg) (hf t ht)⟩
  intro g
  obtain ⟨x,hx⟩ := hr (Set.mem_range_self g)
  rw [← hx]
  exact hs x

#print axioms finite_split
end GlobalProof.FF.Brauer
end
