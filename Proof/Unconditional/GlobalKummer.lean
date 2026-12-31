module

public import Unconditional.GlobalKummerRoot
public import Mathlib.Algebra.Field.ZMod

@[expose] public section


/-!
# Kummer exactness over a possibly imperfect field

Pass to the perfect closure for Hilbert 90. Descend by an iterate of
Frobenius whose exponent is one modulo p, so the chosen Kummer
character is unchanged.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof.Moving.Number Filter
open scoped Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

private theorem krull_restrict (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (E : IntermediateField K L) :
    Continuous (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis K D
  have ev : ∀ᶠ σ : Gal(L/E) in 𝓝 1, ∀ i, σ (b i : L) = (b i : L) := by
    exact eventually_all.mpr fun i => (gal_eval_lc E (b i : L)).eventually_eq 1
  filter_upwards [ev] with σ hσ
  apply hD
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : L) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq, map_sum]
  simp only [map_smul, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, hσ]

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  {p : ℕ} [Fact p.Prime] {ζ : F} (hz : IsPrimitiveRoot ζ p)

include hz in
theorem exponent (n : ℕ) : ∃ m k : ℕ, (ringExpChar F ^ n) * m = 1 + p*k := by
  let q := ringExpChar F ^ n
  have hn : (q : ZMod p) ≠ 0 := by
    intro h
    have d : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
    obtain ⟨k,hk⟩ := d
    apply hz.ne_one (Fact.out : p.Prime).one_lt
    apply (iterateFrobenius F (ringExpChar F) n).injective
    change ζ ^ q = (1 : F) ^ q
    rw [hk,pow_mul,hz.pow_eq_one,one_pow,one_pow]
  let m := ((q : ZMod p)⁻¹).val
  have hm : ((q*m : ℕ) : ZMod p) = 1 := by
    unfold m
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,mul_inv_cancel₀ hn]
  have hp : 1 ≤ q*m := Nat.one_le_iff_ne_zero.mpr fun h =>
    zero_ne_one (α := ZMod p) (by rwa [h,Nat.cast_zero] at hm)
  have he : 1 ≡ q*m [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one,hm])
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hp).mp he
  exact ⟨m,k,by change q*m = _; omega⟩

variable [IsAlgClosure F E]

include hz in
theorem fixed_power {y : E} (h : ∀ g : Gal(E/F), g y = y) :
    ∃ (x : F) (k : ℕ), algebraMap F E x = y ^ (1 + p*k) := by
  let P := perfectClosure F E
  letI : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  letI : IsGalois P E := IsGalois.mk
  have he : y ∈ P := by
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := P) y).mpr
      (fun g => h (g.restrictScalars F))
    rw [← ha]
    exact a.property
  obtain ⟨n,a,ha⟩ := mem_perfectClosure_iff.mp he
  obtain ⟨m,k,hk⟩ := exponent hz n
  exact ⟨a^m,k,by rw [map_pow,ha,← pow_mul,hk]⟩

theorem character_zero (x : Fˣ) :
    (∀ g : Gal(E/F), character hz x g = 0) ↔ ∃ y : Fˣ, y ^ p = x := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := root_exists (p := p) (E := E) x
    obtain ⟨a,k,ha⟩ := fixed_power hz (fun g => (character_eq_zero_iff hz x g hb).mp (h g))
    have eq : algebraMap F E (a / x.val^k) = b := by
      rw [map_div₀,map_pow,ha,pow_add,pow_one,pow_mul,hb,
        mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr x.ne_zero))]
    have nz : a / x.val^k ≠ 0 := fun h0 => nonzero (Fact.out : p.Prime).pos hb
      (eq.symm.trans (by rw [h0,map_zero]))
    refine ⟨Units.mk0 _ nz,Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    apply (algebraMap F E).injective
    change algebraMap F E ((a/x.val^k)^p) = _
    rw [map_pow,eq,hb]
  · rintro ⟨y,rfl⟩ g
    have he : (algebraMap F E y.val)^p = algebraMap F E (y^p).val :=
      by rw [Units.val_pow_eq_pow_val,map_pow]
    exact (character_eq_zero_iff hz _ g he).mpr (g.commutes _)

theorem character_surj (f : Gal(E/F) → ZMod p) (lc : IsLocallyConstant f)
    (add : ∀ g h, f (g*h) = f g + f h) : ∃ x : Fˣ, character hz x = f := by
  let P := perfectClosure F E
  letI : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  letI : IsGalois P E := IsGalois.mk
  let r : Gal(E/P) →* Gal(E/F) := AlgEquiv.restrictScalarsHom F
  have onto : Function.Surjective r := by
    intro a
    have fg : a.toAlgHom.comp P.val = P.val := Subsingleton.elim _ _
    have fixed : ∀ x : P, a.toRingEquiv (algebraMap P E x) =
        algebraMap P E x := fun x => DFunLike.congr_fun fg x
    exact ⟨AlgEquiv.ofRingEquiv fixed,rfl⟩
  let c := fun g : Gal(E/P) => root (E := E) hz (f (r g))
  have cl : IsLocallyConstant c :=
    (lc.comp_continuous (krull_restrict F E P)).comp (root hz)
  have ce (g h : Gal(E/P)) : c (g*h) = c g * (g • c h) := by
    have hf : g • c h = c h := Units.ext (root_fixed hz _ (r g))
    rw [hf]
    unfold c
    rw [map_mul,add,root_add]
  obtain ⟨u,hu⟩ := hilbert90 c cl ce
  have eg (g : Gal(E/F)) : g u.val / u.val = (root hz (f g)).val := by
    obtain ⟨g,rfl⟩ := onto g
    have eq := (congrArg Units.val (hu g)).symm
    rw [Units.val_div_eq_div_val] at eq
    exact eq
  have fixed (g : Gal(E/F)) : g (u.val^p) = u.val^p := by
    rw [map_pow,← div_eq_one_iff_eq (pow_ne_zero _ u.ne_zero),← div_pow,eg,root_pow]
  obtain ⟨x,k,hx⟩ := fixed_power hz fixed
  have nx : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (pow_ne_zero _ u.ne_zero) (hx.symm.trans (map_zero _))
  let a := Units.mk0 x nx
  have ha : (u.val^(1+p*k))^p = algebraMap F E a.val := (pow_right_comm _ _ _).trans hx.symm
  refine ⟨a,funext fun g => root_inj (E := E) hz (Units.ext ?_)⟩
  rw [character_spec hz _ g ha,map_pow,← div_pow,eg,pow_add,pow_one,pow_mul,
    root_pow,one_pow,mul_one]

#print axioms character_zero
#print axioms character_surj
end GlobalProof.FF.Kummer
end
