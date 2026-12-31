module

public import NewProof.TowerWindow
public import NewProof.TowerReduction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The window used by the diagonal argument is chosen before the
upper coefficient layer. The change of residue field preserves its
uniform bounds through the explicit isomorphism of truncated rings. -/
noncomputable section
namespace NewProof.Tower
open IsLocalRing LiftingAudit PowerSeries NewProof.Graded NewProof.Diagonal
open IsDiscreteValuationRing (addVal)
set_option maxRecDepth 4200
variable {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] {m p : ℕ} {π : R}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "T" => Graded.trunc (maximalIdeal R) m
local notation "q" => proj (maximalIdeal R) m

variable [Fact p.Prime] [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem window_iso (hp : Irreducible π) (hm : 1 ≤ m)
    (hr : (p:R) ∈ 𝔪 ^ m) (e : k ≃+* κ) :
    ∃ u : T ≃+* Level k m, level k m X = u (q π) := by
  obtain ⟨s,hs,_⟩ := Coefficient.at_height hm hr
  have hn : IsNilpotent (q π) := by
    refine ⟨m,?_⟩
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (by rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _) _
  obtain ⟨g,hx,hc⟩ := nil_map (s.comp e.toRingHom) (q π) hn
  have sur := window_surj hp hm e _ (fun x => hs (e x)) g hx hc
  have eq := window_ker hp g hx
  let a := (Ideal.quotEquivOfEq eq.symm).trans (RingHom.quotientKerEquivOfSurjective sur)
  refine ⟨a.symm,a.eq_symm_apply.mpr ?_⟩
  change a (Ideal.Quotient.mk _ X) = q π
  exact (RingHom.quotientKerEquivOfSurjective_apply_mk sur X).trans hx

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h r : ℕ}

def Window (p : ℕ) (i : ι) (π : R) (h : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (_ : TopologicalSpace L) (_ : DiscreteTopology L)
    (w t b c : ℕ) (u : Graded.trunc 𝔪 (w+1) ≃+* Level L (w+1)),
    level L (w+1) X = u (proj 𝔪 (w+1) π) ∧ w = p^t ∧ 2 ≤ w ∧ 3*w ≤ h ∧
    b+c ≤ w-1 ∧ LevelBounds L i b c w

theorem choose_window (k : Type) [Field k] [Finite k] [CharP k p] (i : ι) :
    ∃ h : ℕ, 2 ≤ h ∧ ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Finite (ResidueField R)] [CharP (ResidueField R) p] (π : R), Irreducible π →
      (p:R) ∈ maximalIdeal R ^ h → (k ≃+* ResidueField R) → Window p i π h := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  obtain ⟨w,b,c,⟨t,ht⟩,hw,hbc,hb⟩ := window_length i k p
  refine ⟨3*w,by omega,?_⟩
  intro R _ _ _ _ _ π hp hr e
  obtain ⟨u,hu⟩ := window_iso (m:=w+1) hp (by omega) (Ideal.pow_le_pow_right
    (show w+1 ≤ 3*w by omega) hr) e
  exact ⟨k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    w,t,b,c,u,hu,ht,hw,le_rfl,hbc,hb⟩

#print axioms choose_window
end NewProof.Tower
end
