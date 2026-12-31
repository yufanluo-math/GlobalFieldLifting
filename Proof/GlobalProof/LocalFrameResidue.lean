module

public import GlobalProof.Finiteness
public import GlobalProof.Frob

@[expose] public section


/-!
# Roots of unity in the residue field of a prolongation

Every nonzero residue class comes from a finite extension and is the
reduction of a root of unity of order prime to the characteristic.
-/
noncomputable section
namespace GlobalProof.FF.Point
open IsLocalRing
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

theorem nonzero_cast (a : Point K) {m : ℕ} (hm : (m : ResidueField a.v.val) ≠ 0) :
    (m : ResidueField a.w) ≠ 0 := by
  let i : a.v.val →+* a.w := (algebraMap K Ω).comp a.v.val.subtype |>.codRestrict
    a.w.toSubring (by
      intro x
      show algebraMap K Ω x.val ∈ a.w
      rw [← ValuationSubring.mem_comap,a.liesOver]
      exact x.property)
  have hu : IsUnit (m : a.v.val) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    exact hm
  have hu' := hu.map i
  rw [map_natCast] at hu'
  simpa only [map_natCast] using (residue_ne_zero_iff_isUnit _).mpr hu'

theorem nonzero_ambient {L : Type} [Field L] (u : ValuationSubring L) {m : ℕ}
    (hm : (m : ResidueField u) ≠ 0) : (m : L) ≠ 0 := by
  intro e
  apply hm
  have he : (m : u) = 0 := u.subtype_injective (by rw [map_natCast,e,map_zero])
  rw [← map_natCast (residue u),he,map_zero]

private theorem functionField_tower (F : Type) [Field F] [Algebra (RatFunc F) K]
    [FunctionField F K] (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra (RatFunc F) E] [IsScalarTower (RatFunc F) K E] : FunctionField F E :=
  Module.Finite.trans K E

private theorem nonunits_comap {L : Type} [Field L] (u : ValuationSubring Ω)
    (f : L →+* Ω) (x : L) : x ∈ (u.comap f).nonunits ↔ f x ∈ u.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or,ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap,map_inv₀,map_eq_zero_iff _ f.injective]

private theorem nonzero_characteristic (F K : Type) [Field F] [Finite F] [Field K]
    [Algebra (RatFunc F) K] : ringChar K ≠ 0 := by
  have f : F →+* K := (algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))
  let : CharP K (ringChar F) := charP_of_injective_ringHom (f := f) f.injective _
  rw [ringChar.eq K (ringChar F)]
  exact (CharP.prime_ringChar F).ne_zero

theorem torsion (a : Point K) (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (r : ResidueField a.w) (hr : r ≠ 0) :
    ∃ m : ℕ, (m : ResidueField a.v.val) ≠ 0 ∧ r^m = 1 := by
  obtain ⟨x,rfl⟩ := residue_surjective r
  let E := IntermediateField.adjoin K {x.val}
  let y : E := ⟨x.val,IntermediateField.mem_adjoin_simple_self K x.val⟩
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x.val)
  let : Algebra (RatFunc F) E := ((algebraMap K E).comp (algebraMap (RatFunc F) K)).toAlgebra
  let : IsScalarTower (RatFunc F) K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FunctionField F E := functionField_tower F (K:=K) E
  let u := a.w.comap E.val.toRingHom
  have hne : u ≠ ⊤ := by
    intro h
    apply a.v.property
    rw [← a.liesOver]
    apply top_unique
    intro z _
    have he : algebraMap K E z ∈ u := by rw [h]; exact ValuationSubring.mem_top _
    change E.val (algebraMap K E z) ∈ a.w at he
    rw [E.val.commutes] at he
    exact he
  let v : FinPrime E := ⟨u,hne⟩
  let : Finite (ResidueField u) := finite_residue F v
  let : Fintype (ResidueField u) := Fintype.ofFinite _
  let z : u := ⟨y,x.property⟩
  have hz : residue u z ≠ 0 := by
    rw [Ne,residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff]
    rw [Ne,residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff] at hr
    exact fun h => hr ((nonunits_comap a.w E.val.toRingHom y).mp h)
  let n := Fintype.card (ResidueField u)
  have hp : (n : ResidueField a.v.val) = 0 := by
    obtain ⟨d,_,hd⟩ := FiniteField.card (ResidueField u) (ringChar (ResidueField u))
    have hchar : ringChar (ResidueField u) = ringChar (ResidueField a.v.val) := by
      calc
        _ = ringChar E := residueChar_eq (nonzero_characteristic F E) v
        _ = ringChar K := by
          let : CharP E (ringChar K) := charP_of_injective_ringHom
            (f:=algebraMap K E) (algebraMap K E).injective _
          exact ringChar.eq E (ringChar K)
        _ = _ := (residueChar_eq (nonzero_characteristic F K) a.v).symm
    unfold n
    rw [hd,hchar,Nat.cast_pow,ringChar.Nat.cast_ringChar,zero_pow (show (d:ℕ) ≠ 0 from d.ne_zero)]
  refine ⟨n - 1,?_,?_⟩
  · have hn : 1 ≤ n := Fintype.one_lt_card.le
    rw [Nat.cast_sub hn,hp,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  · have he : residue u (z^(n-1)-1) = 0 := by
      rw [map_sub,map_pow,map_one,sub_eq_zero]
      exact FiniteField.pow_card_sub_one_eq_one _ hz
    rw [residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff] at he
    have h := (nonunits_comap a.w E.val.toRingHom ((z^(n-1)-1 : u) : E)).mp he
    change E.val.toRingHom (u.subtype (z^(n-1)-1)) ∈ a.w.nonunits at h
    rw [map_sub,map_pow,map_one,map_sub,map_pow,map_one] at h
    rw [← sub_eq_zero,← map_pow,← map_one (residue a.w),← map_sub,
      residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff]
    change a.w.subtype (x^(n-1)-1) ∈ a.w.nonunits
    rw [map_sub,map_pow,map_one]
    exact h

theorem integral_root (a : Point K) {m : ℕ} (hm : m ≠ 0) {x : Ω} (hx : x^m = 1) : x ∈ a.w := by
  apply (a.w.valuation_le_one_iff _).mp
  apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ a.w.valuation x) hm).mp
  rw [← map_pow,hx,map_one]

theorem residue_root (a : Point K) (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (r : ResidueField a.w) (hr : r ≠ 0) :
    ∃ (m : ℕ) (x : a.w), (m : ResidueField a.v.val) ≠ 0 ∧ x^m = 1 ∧ residue a.w x = r := by
  obtain ⟨m,hm,hpow⟩ := a.torsion F r hr
  have hn : m ≠ 0 := by rintro rfl; simp at hm
  let : NeZero m := ⟨hn⟩
  let : NeZero (m : Ω) := ⟨nonzero_ambient a.w (a.nonzero_cast hm)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  let x : a.w := ⟨ζ,a.integral_root hn hζ.pow_eq_one⟩
  have hx : x^m = 1 := by
    apply a.w.subtype_injective
    rw [map_pow,map_one]
    exact hζ.pow_eq_one
  have hp : IsPrimitiveRoot (residue a.w x) m := by
    refine ⟨by rw [← map_pow,hx,map_one],fun n he => ?_⟩
    have h : x^n = 1 := unique_root (a.nonzero_cast hm)
      (by rw [← pow_mul,mul_comm,pow_mul,hx,one_pow]) (one_pow _)
      (by rw [map_pow,he,map_one])
    apply hζ.dvd_of_pow_eq_one
    have h' := congrArg a.w.subtype h
    rw [map_pow,map_one] at h'
    exact h'
  obtain ⟨n,_,he⟩ := hp.eq_pow_of_pow_eq_one hpow
  exact ⟨m,x^n,hm,by rw [← pow_mul,mul_comm,pow_mul,hx,one_pow],by rw [map_pow,he]⟩

#print axioms residue_root
end GlobalProof.FF.Point
end
