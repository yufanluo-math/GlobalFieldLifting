module

public import NewProof.Diagonal
public import NewProof.CoefficientSection
public import NewProof.MixedNorm
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.Topology.UniformSpace.DiscreteUniformity

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Below the ramification index the window is the full truncated
power-series ring. The coordinate is sent to the specified uniformizer. -/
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

theorem nil_map {A : Type} [CommRing A] (f : k →+* A) (x : A) (nil : IsNilpotent x) :
    ∃ g : k⟦X⟧ →+* A, g X = x ∧ ∀ a, g (C a) = f a := by
  let : UniformSpace k := ⊥
  let : UniformSpace A := ⊥
  let : DiscreteUniformity k := ⟨rfl⟩
  let : DiscreteUniformity A := ⟨rfl⟩
  have cf : Continuous f := continuous_of_discreteTopology
  have hx : HasEval x := nil.isTopologicallyNilpotent
  refine ⟨eval₂Hom cf hx,?_,?_⟩
  · rw [coe_eval₂Hom,eval₂_X]
  · intro a
    rw [coe_eval₂Hom,eval₂_C]

theorem window_surj (hp : Irreducible π) (hm : 1 ≤ m) (e : k ≃+* κ)
    (s : k →+* T) (hs : ∀ x, res 𝔪 hm (s x) = e x)
    (g : k⟦X⟧ →+* T) (hx : g X = q π) (hc : ∀ a, g (C a) = s a) :
    Function.Surjective g := by
  have digit (x : R) : ∃ a y, q x = s a + q π * q y := by
    let a := e.symm (residue R x)
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (s a)
    have he : residue R z = residue R x :=
      (congrArg (res 𝔪 hm) hz).trans ((hs a).trans (e.apply_symm_apply _))
    have hc' : x - z ∈ 𝔪 := (residue_eq_zero_iff _).mp (by rw [map_sub,he,sub_self])
    rw [hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hc'
    obtain ⟨y,hy⟩ := hc'
    refine ⟨a,y,?_⟩
    rw [← map_mul,← hy,map_sub,← hz,add_sub_cancel]
  have step (b : ℕ) (x : R) : ∃ f : k⟦X⟧, ∃ y : R, q x = g f + (q π)^b * q y := by
    induction b generalizing x with
    | zero => exact ⟨0,x,by rw [map_zero,pow_zero,one_mul,zero_add]⟩
    | succ b ih =>
      obtain ⟨a,y,hy⟩ := digit x
      obtain ⟨f,z,hz⟩ := ih y
      refine ⟨C a + X*f,z,?_⟩
      rw [hy,hz,map_add,map_mul,hc,hx,mul_add,pow_succ',mul_assoc,add_assoc]
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f,y,hy⟩ := step m x
  have hπ : q π ^ m = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (by rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _) _
  rw [hπ,zero_mul,add_zero] at hy
  exact ⟨f,hy.symm⟩

theorem window_ker (hp : Irreducible π) (g : k⟦X⟧ →+* T) (hx : g X = q π) :
    RingHom.ker g = (Ideal.span ({X} : Set k⟦X⟧)) ^ m := by
  have mem : (X:k⟦X⟧)^m ∈ RingHom.ker g := by
    rw [RingHom.mem_ker,map_pow,hx,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (by rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _) _
  have hn : RingHom.ker g ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at mem
    exact pow_ne_zero _ X_ne_zero mem
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hn X_irreducible
  have mb : m ≤ b := by
    have h : (X:k⟦X⟧)^b ∈ RingHom.ker g := hb.symm ▸ Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker,map_pow,hx,← map_pow,Ideal.Quotient.eq_zero_iff_mem,hp.maximalIdeal_eq,
      Mixed.valuation_mem hp,hp.addVal_pow] at h
    exact_mod_cast h
  refine le_antisymm ?_ ?_
  · rw [hb,← Ideal.span_singleton_pow]; exact Ideal.pow_le_pow_right mb
  · rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]; exact mem

#print axioms window_surj
#print axioms window_ker
end NewProof.Tower
end
