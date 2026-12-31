module

public import NewProof.TemporaryLiterature
public import NewProof.MixedSmall

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From the arithmetic statements to the precise §5.1 interface
-/
noncomputable section
namespace NewProof.Temporary
open Moving Inertia
variable {G P B U Γ M : Type} [Group G] [TopologicalSpace G] [Group U] [Group Γ]
    [DecidableEq P] {X : Sites G P B} {r : B} {p m : ℕ} {inv : Invariants X p}
    {Sa S : Finset P} {η : G →* U} {ν : U →* (ZMod p)ˣ}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ}

theorem Literature.boundary (ar : Literature X Sa η ν inv) (e : χ.comp σ = ν.comp η)
    (r : B) : KillsBoundaries X σ χ inv r := by
  have h := ar.localField.boundary
  rw [← e] at h
  exact h r

omit [DecidableEq P] in
theorem prime_norm (p q : ℕ) (hq : (q : ZMod (p^2)) = 1) : (q : ZMod p) = 1 := by
  let f := ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) (ZMod p)
  simpa only [map_natCast,map_one] using congrArg f hq

theorem Literature.split [NeZero p] (ar : Literature X Sa η ν inv)
    (hr : X.prime r ∉ Sa) (sp : X.Split η.ker r)
    {q : ℕ} (T : Mixed.PrimeData X r p q) (hq : (q : ZMod (p^2)) = 1) :
    Nonempty (SplitCup.Facts X r p p (inv r)) := by
  have hs : X.Split (ν.comp η).ker r := by
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (sp hg),map_one]
  refine ar.localField.split hr hs T ⟨1,(pow_one _).symm⟩ (prime_norm p q hq) ?_
  intro _ e
  subst p
  exact hq

variable [Fact p.Prime] [Finite Γ] [AddCommGroup M] [Module (ZMod p) M] [Finite M]

theorem Literature.inputs (ar : Literature X Sa η ν inv)
    (fields : Mixed.AtQuotients X Sa η p)
    (norm : P → ℕ) (tame : ∀ r, X.prime r ∉ Sa → Mixed.PrimeData X r p (norm (X.prime r)))
    (hn : ∀ r, X.prime r ∉ Sa → η (X.φ r) = 1 → (norm (X.prime r) : ZMod (p^2)) = 1)
    (hs : Sa ⊆ S) (surj : Function.Surjective σ) (cont : IsLocallyConstant σ)
    (sup : X.Supported S σ) (le : σ.ker ≤ η.ker) (e : χ.comp σ = ν.comp η)
    (ρ : Γ →* (M ≃ₗ[ZMod p] M)) :
    Nonempty (Inputs X σ ρ χ inv S) := by
  classical
  obtain ⟨_,fld⟩ := fields S hs Γ σ surj cont sup le
  obtain ⟨old⟩ := fld.ar S (Finset.Subset.refl _)
  have outside (r : B) (h : X.prime r ∉ S) : X.prime r ∉ Sa := fun u => h (hs u)
  refine ⟨old.cheb,cont,old.frob,fld.ram,?_,?_,?_,?_⟩
  · intro r hr
    exact (ar.localField.scalar r (outside r hr)).choose_spec.free
  · intro r hr sp
    have ho := outside r hr
    exact (ar.split ho (sp.trans le) (tame r ho) (hn r ho (le (sp (X.φmem r))))).some
  · intro r hr sp
    apply ar.localField.unram r (outside r hr)
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (le (sp hg)),map_one]
  · intro L fin t dt inc
    exact (ar.globalField Γ M σ χ ρ L t cont e dt (hs.trans inc) (Mixed.support_weaken sup inc)).some

#print axioms Literature.inputs
end NewProof.Temporary
end
