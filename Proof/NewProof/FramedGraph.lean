module

public import NewProof.FramedParameters

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reindexing the analytic graph

The free coordinate map is a literal selection, so the local inverse on
the representation space requires no change of basis.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing Filter
open scoped Topology

variable {O E k n G u c : Type} [CommRing O] [IsLocalRing O] [TopologicalSpace O]
    [NontriviallyNormedField E] [Field k] [Fintype n] [DecidableEq n]
    [Group G] [TopologicalSpace G] [Fintype u] [Fintype c]
    {incl : O →+* E} {β : G →* GL n k} {j : k →+* ResidueField O}
    {ψ : G →* Oˣ} {T : Finset G} {ρ₀ : G →* GL n O}
    {F : ((c ⊕ u) → E) → c → E} {a : (c ⊕ u) → E}
    {χ : (u → E) → (c ⊕ u) → E}

theorem graph (e : (c ⊕ u) ≃ Coord T n) (d : (c ⊕ u) → E)
    (hρ : Lifts β j ψ ρ₀) (hcen : entries incl T ρ₀ ∘ e = a + d)
    (hχ : Params F a χ)
    (hlift : ∀ᶠ z in 𝓝 a, F z = 0 →
      ∃ ρ, Lifts β j ψ ρ ∧ entries incl T ρ ∘ e = z + d)
    (hrel : ∀ ρ, Lifts β j ψ ρ → F (entries incl T ρ ∘ e - d) = 0) :
    Nonempty (EntryParameters incl β j ψ T u ρ₀) := by
  let pick : u ↪ Coord T n := ⟨fun i => e (.inr i),fun _ _ h => Sum.inr.inj (e.injective h)⟩
  let α := fun y => χ (y - free d) + d
  have ht : Params (fun z => F (z - d)) (a+d) α := translated hχ d
  have hbase : entries incl T ρ₀ ∘ pick = free (a+d) := congrArg free hcen
  have hback : ContinuousAt (fun z : Coord T n → E => z ∘ e) (entries incl T ρ₀) :=
    (continuous_pi fun i => continuous_apply (e i)).continuousAt
  have heq : Tendsto (fun z : Coord T n → E => z ∘ e) (𝓝 (entries incl T ρ₀)) (𝓝 (a+d)) := by
    rw [← hcen]
    exact hback
  have ha : Tendsto (fun y => α y - d) (𝓝 (free (a+d))) (𝓝 a) := by
    have h := (ht.1.continuousAt.sub (continuousAt_const (y := d))).tendsto
    change Tendsto (fun y => α y - d) _ (𝓝 (α (free (a+d)) - d)) at h
    rwa [ht.2.1,add_sub_cancel_right] at h
  refine ⟨⟨pick,(fun y => α y ∘ e.symm),hρ,?_,?_,?_,?_⟩⟩
  · rw [hbase]
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp ht.1 (e.symm i)
  · rw [hbase,ht.2.1,← hcen]
    exact funext fun i => congrArg (entries incl T ρ₀) (e.apply_symm_apply i)
  · rw [hbase]
    filter_upwards [ht.2.2.1,ha.eventually hlift] with y hy hs
    obtain ⟨ρ,hρ',hρe⟩ := hs hy.1
    refine ⟨?_,ρ,hρ',?_⟩
    · funext i
      change α y (e.symm (e (.inr i))) = _
      rw [e.symm_apply_apply]
      exact congrFun hy.2 i
    · rw [sub_add_cancel] at hρe
      rw [← hρe]
      exact funext fun i => congrArg (entries incl T ρ) (e.apply_symm_apply i).symm
  · filter_upwards [heq.eventually ht.2.2.2] with z hz
    rintro ⟨ρ,hρ',rfl⟩
    have he := hz (hrel ρ hρ')
    change α (free (entries incl T ρ ∘ e)) ∘ e.symm = _
    rw [he]
    exact funext fun i => congrArg (entries incl T ρ) (e.apply_symm_apply i)

#print axioms graph
end NewProof.Framed
