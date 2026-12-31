module

public import GlobalProof.LocalFrameAction
public import GlobalProof.CartierCoordinates
public import GlobalProof.Admissibility

@[expose] public section


/-!
# Local realization of prime-to-characteristic roots of unity

The two embeddings into the local algebraic closure identify the global
roots of unity of order dividing m with all m-torsion in the units of
the local separable closure. The identification intertwines the actions.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open ValuativeRel GroundTheory.ProfCoh
set_option maxRecDepth 10500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type} [Field K] {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)
    {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0)
local notation "Ω" => AlgebraicClosure K
local notation "μ" => Additive (rootsOfUnity m Ω)

include hm in
theorem exists_root (x : μ) : ∃ y : Eˣ, C.B x.toMul.val.val = C.j y.val := by
  obtain ⟨y,h,_⟩ := C.local_root hm ((mem_rootsOfUnity' _ _).mp x.toMul.property)
  have hy : y ≠ 0 := by
    intro hy
    rw [hy,map_zero] at h
    exact x.toMul.val.ne_zero (C.B.injective (h.trans (map_zero _).symm))
  exact ⟨Units.mk0 y hy,h⟩

def roots : μ →+ Additive Eˣ :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (exists_root C hm x).choose) (by
    intro x y
    apply Additive.toMul.injective
    apply Units.ext
    apply C.j.injective
    change C.j (exists_root C hm (x+y)).choose.val =
      C.j ((exists_root C hm x).choose.val * (exists_root C hm y).choose.val)
    rw [map_mul,← (exists_root C hm (x+y)).choose_spec,
      ← (exists_root C hm x).choose_spec,← (exists_root C hm y).choose_spec]
    exact map_mul C.B _ _)

theorem roots_spec (x : μ) : C.B x.toMul.val.val = C.j (roots C hm x).toMul.val :=
  (exists_root C hm x).choose_spec

theorem roots_inj : Function.Injective (roots C hm) := by
  intro x y h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply C.B.injective
  rw [roots_spec C hm,roots_spec C hm,h]

theorem roots_range (u : Additive Eˣ) (hu : m • u = 0) : ∃ x : μ, roots C hm x = u := by
  have h : u.toMul.val ^ m = 1 := by
    have hh := congrArg (fun z : Additive Eˣ => z.toMul.val) hu
    simpa only [toMul_nsmul,Units.val_pow_eq_pow_val,toMul_zero,Units.val_one] using hh
  obtain ⟨x,hx,hx'⟩ := C.global_root hm h
  have hn : x ≠ 0 := by
    intro hn
    rw [hn,map_zero] at hx
    exact u.toMul.ne_zero (C.j.injective (hx.symm.trans (map_zero _).symm))
  let z : μ := Additive.ofMul ⟨Units.mk0 x hn,(mem_rootsOfUnity' _ _).mpr hx'⟩
  refine ⟨z, Additive.toMul.injective (Units.ext (C.j.injective ?_))⟩
  exact (roots_spec C hm z).symm.trans hx

theorem roots_act (g : Gal(E/F)) (x : μ) :
    roots C hm (rootMap m (C.e g).val x) =
      (galUnits.{0} F E).ρ g (roots C hm x) := by
  apply Additive.toMul.injective
  apply Units.ext
  apply C.j.injective
  exact (roots_spec C hm _).symm.trans (C.comm g _ _ (roots_spec C hm x))

include C in
theorem residue_pow {p : ℕ} [Fact p.Prime] (j : ℕ) (hp : residueChar a.v ≠ p) :
    ((p^j : ℕ) : 𝓀[F]) ≠ 0 := by
  rw [Nat.cast_pow]
  refine pow_ne_zero _ ?_
  intro h
  have h' : (p : IsLocalRing.ResidueField a.v.val) = 0 := C.residue.injective
    (by rw [map_natCast,map_zero,h])
  exact hp (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h')

#print axioms roots_range
#print axioms roots_act
end GlobalProof.FF.Euler
end
