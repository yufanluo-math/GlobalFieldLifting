module

public import GlobalProof.QuadApprox
public import GlobalProof.Curve

@[expose] public section


/-!
# Equivariant local targets

The prescribed value at a conjugate valuation is determined by the
valuation itself because the original value is fixed by its stabilizer.
-/
noncomputable section
namespace GlobalProof.FF.Quad
open scoped Pointwise Topology
variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K

private def pulled (v : FinPrime K) (g : Γ) : ValuationSubring Ω :=
  (base v).w.comap g.toAlgHom.toRingHom

private theorem below (v : FinPrime K) (g : Γ) :
    (pulled v g).comap (algebraMap K Ω) = v.val := by
  unfold pulled
  rw [ValuationSubring.comap_comap,show g.toAlgHom.toRingHom.comp (algebraMap K Ω) =
    algebraMap K Ω from RingHom.ext g.commutes]
  exact (base v).liesOver

private theorem same {v : FinPrime K} {g h : Γ} (he : pulled v g = pulled v h) :
    h * g⁻¹ ∈ D (base v) := by
  apply MulAction.mem_stabilizer_iff.mpr
  apply ValuationSubring.ext
  intro x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,mul_inv_rev,inv_inv]
  change g (h.symm x) ∈ (base v).w ↔ x ∈ (base v).w
  change h.symm x ∈ pulled v g ↔ x ∈ (base v).w
  rw [he]
  change h (h.symm x) ∈ (base v).w ↔ _
  rw [h.apply_symm_apply]

theorem all_conjugates (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
    (S : Finset (FinPrime K)) (t : S → Ω) (hnt : ∀ v, t v ≠ 0)
    (hfix : ∀ v : S, ∀ g : D (base v.val), g.val (t v) = t v) :
    ∃ b : Ω, ∀ (v : S) (g : Γ), g b / t v - 1 ∈ (base v.val).w.nonunits := by
  let : CompactSpace Γ := ag_compact K
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let J := S × Γ
  let u : J → ValuationSubring Ω := fun a => pulled a.1.val a.2
  let y : J → Ω := fun a => a.2.symm (t a.1)
  have hu (j : J) : u j ≠ ⊤ := by
    intro e
    apply j.1.val.property
    rw [← below j.1.val j.2]
    change (u j).comap (algebraMap K Ω) = ⊤
    rw [e]
    exact top_unique (fun _ _ => ValuationSubring.mem_top _)
  have fst : IsLocallyConstant (fun j : J => j.1) :=
    (IsLocallyConstant.of_discrete (id : S → S)).comp_continuous continuous_fst
  have hl (x : Ω) : IsLocallyConstant (fun j => x ∈ u j) := by
    exact (fst.prodMk ((gal_eval_lc K x).comp_continuous continuous_snd)).comp
      (fun a : S × Ω => a.2 ∈ (base a.1.val).w)
  have hy : IsLocallyConstant y := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro j
    have he : IsLocallyConstant (fun i : J => i.2.symm (t j.1)) :=
      (gal_eval_lc K (t j.1)).comp_continuous (continuous_snd.inv)
    filter_upwards [fst.eventually_eq j,he.eventually_eq j] with i h₁ h₂
    change i.2.symm (t i.1) = _
    change i.1 = j.1 at h₁
    rw [h₁]
    exact h₂
  have hn (j : J) : y j ≠ 0 := (map_ne_zero j.2.symm).mpr (hnt j.1)
  have hf : Function.FactorsThrough y u := by
    rintro ⟨v,g⟩ ⟨w,h⟩ he
    change pulled v.val g = pulled w.val h at he
    have ev : v = w := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← below v.val g,← below w.val h,he]
    subst w
    change g.symm (t v) = h.symm (t v)
    apply h.injective
    rw [h.apply_symm_apply]
    exact hfix v ⟨h * g⁻¹,same he⟩
  obtain ⟨b,hb⟩ := approximate_family F (K:=K) u hu hl y hy hn hf
  refine ⟨b,fun v g => ?_⟩
  have h := hb (v,g)
  change b / g.symm (t v) - 1 ∈ (pulled v.val g).nonunits at h
  rw [ValuationSubring.mem_nonunits_iff_or,pulled,ValuationSubring.mem_comap] at h
  rw [ValuationSubring.mem_nonunits_iff_or]
  have e : g (b / g.symm (t v) - 1) = g b / t v - 1 := by
    rw [map_sub,map_div₀,g.apply_symm_apply,map_one]
  rw [← e,← map_inv₀]
  exact h.imp (fun a => by rw [a,map_zero]) id

#print axioms all_conjugates
end GlobalProof.FF.Quad
end
