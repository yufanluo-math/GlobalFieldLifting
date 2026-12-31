module

public import NewProof.LocalPlaceNorm
public import GroundTheory.GlobalFields.KummerTheory.LocalIndexAtPlace

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The actual cyclotomic coordinate in every finite quotient, at the
specified Frobenius and inertia of each finite branch away from p.
The local constancy calculation uses the digit estimate from
TheExactArithmeticFiniteProjectionOfTheChosenCompactMatrixAndPadicCyclotomicGroupIsLocallyConstant433. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.ProfCoh GroundTheory.LocalField
open GroundTheory.Global ValuativeRel Filter Topology

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime]

def cyclotomic (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime] :
    Gal(Ω/K) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut Gal(Ω/K) Ω)

def cycloDigits (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (p r : ℕ) [Fact p.Prime] :
    Gal(Ω/K) →* (ZMod (p^r))ˣ :=
  (Units.map (PadicInt.toZModPow r).toMonoidHom).comp (cyclotomic K Ω p)

omit [NumberField K] [IsAlgClosure K Ω] in
theorem cyclo_lc (r : ℕ) : IsLocallyConstant (cycloDigits K Ω p r) := by
  have h : IsLocallyConstant (PadicInt.toZModPow (p := p) r) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have pos : (0 : ℝ) < (p : ℝ) ^ (-(r : ℤ)) :=
      zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    filter_upwards [Metric.ball_mem_nhds x pos] with y hy
    have small : ‖y-x‖ < (p : ℝ) ^ (-(r : ℤ)) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) r).mp small.le
  have h' := h.comp_continuous (Units.continuous_val.comp (cyclotomicCharacter.continuous p K Ω))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [h'.eventually_eq x] with y hy
  exact Units.ext hy

theorem cyclotomic_value (g : Gal(Ω/K)) (a : ℕ)
    (h : ∀ r : ℕ, ∀ x : Ω, x^(p^r) = 1 → g x = x^a) : (cyclotomic K Ω p g).val = (a:ℤ_[p]) := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let : CharZero Ω := Algebra.charZero_of_charZero K _
  let : ∀ r, HasEnoughRootsOfUnity Ω (p^r) := fun _ => inferInstance
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p^r)
  rw [map_natCast]
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have ht : g ζ = ζ ^ (PadicInt.toZModPow r (cyclotomic K Ω p g).val).val :=
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Gal(Ω/K) Ω g) ζ hζ.pow_eq_one
  rw [← ht,h r ζ hζ.pow_eq_one,ZMod.val_natCast]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one).symm

theorem residue_card (v : FinPlace K) :
    Nat.card 𝓀[v.adicCompletion K] = placeNorm (.inl v) := by
  rw [natCard_residueField_adicCompletion, Ideal.absNorm_apply]
  rfl

omit [IsAlgClosure K Ω] in
theorem fin_root (v : FinPlace K) (hv : ¬ Above p v) (i : FinEmbedding Ω v)
    (r : ℕ) (x : Ω) (hx : x^(p^r) = 1) :
    i x ∈ unramifiedRoots (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) := by
  let m := p^r
  have hcop : (Nat.card 𝓀[v.adicCompletion K]).Coprime m := by
    rw [residue_card]
    exact (norm_coprime v hv).symm.pow_right _
  have hd : m ∣ Nat.card 𝓀[v.adicCompletion K] ^ m.totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ Nat.card_pos)).mp (Nat.ModEq.pow_totient hcop).symm
  refine ⟨m.totient,(Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos r)).ne',?_⟩
  obtain ⟨c,hc⟩ := hd
  rw [hc, pow_mul, ← map_pow, show x^m = 1 from hx, map_one, one_pow]

theorem cyclotomic_inertia (v : FinPlace K) (hv : ¬ Above p v) (i : FinEmbedding Ω v)
    (g : FinGroup v) (hg : g ∈ finInertia v) : cyclotomic K Ω p (atFin i g) = 1 := by
  apply Units.ext
  rw [Units.val_one, ← Nat.cast_one (R := ℤ_[p])]
  apply cyclotomic_value
  intro r x hx
  apply i.injective
  change i (atFin i g x) = i (x^1)
  rw [atFin,decompHom_apply,pow_one]
  exact (unramifiedDegree_eq_one_iff g).mp hg (i x) (fin_root v hv i r x hx)

theorem cyclotomic_frob (M : Orientation K) (v : FinPlace K) (hv : ¬ Above p v)
    (i : FinEmbedding Ω v) (z : ℤ) :
    (cyclotomic K Ω p (atFin i (M.frob v i z))).val = (placeNorm (.inl v):ℤ_[p]) := by
  apply cyclotomic_value
  intro r x hx
  apply i.injective
  change i (atFin i (M.frob v i z) x) = i (x^placeNorm (.inl v))
  rw [atFin,decompHom_apply,map_pow,← residue_card]
  exact (unramifiedDegree_eq_ofAdd_one_iff _).mp (M.frob_degree v i z)
    (i x) (fin_root v hv i r x hx)

namespace Orientation
variable (M : Orientation K) {S : Finset (Place K)}

theorem cyclotomic_supported (hS : ContainsRequired p S) :
    (M.sites Ω).Supported S (cyclotomic K Ω p) := by
  intro b hb
  cases b with
  | infinite w l => exact (hb (hS.2 w)).elim
  | finite v i z =>
    rintro _ ⟨g,hg,rfl⟩
    exact cyclotomic_inertia v (fun h => hb (hS.1 v h)) i g hg

theorem cyclotomic_norm (hS : ContainsRequired p S) (b : Branch K Ω)
    (hb : (M.sites Ω).prime b ∉ S) :
    (cyclotomic K Ω p ((M.sites Ω).φ b)).val = (placeNorm ((M.sites Ω).prime b) : ℤ_[p]) := by
  cases b with
  | infinite w l => exact (hb (hS.2 w)).elim
  | finite v i z => exact cyclotomic_frob M v (fun h => hb (hS.1 v h)) i z

theorem unity (hS : ContainsRequired p S) (r : ℕ) (b : Branch K Ω)
    (hb : (M.sites Ω).prime b ∉ S)
    (he : cycloDigits K Ω p r ((M.sites Ω).φ b) = 1) :
    ∃ n, placeNorm ((M.sites Ω).prime b) = 1 + p^r*n := by
  let q := placeNorm ((M.sites Ω).prime b)
  have hq : 1 ≤ q := by
    cases b with
    | infinite w j => exact le_rfl
    | finite v i z => exact Nat.card_pos (α := 𝓞 K ⧸ v.asIdeal)
  have h : PadicInt.toZModPow r (cyclotomic K Ω p ((M.sites Ω).φ b)).val = 1 :=
    congrArg Units.val he
  rw [M.cyclotomic_norm hS b hb,map_natCast,← Nat.cast_one (R := ZMod (p^r))] at h
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hq).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm
  exact ⟨n,by change q = 1 + p^r*n; omega⟩

end Orientation

#print axioms Orientation.cyclotomic_supported
#print axioms Orientation.cyclotomic_norm
#print axioms Orientation.unity

end NewProof.Local
