module

public import NewProof.SelmerInertia
public import NewProof.LocalStabilizer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Tame coordinates on local cohomology

The group presentation used in Section 4 also gives the local
description at a selected prime. With trivial action, all cochains
in the calculation are genuine continuous additive characters.
-/
noncomputable section
namespace NewProof.Selmer
open IsLocalRing

variable {R H E : Type} [CommRing R] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {p q k : ℕ} {P : Subgroup H}

omit [IsTopologicalGroup H] in
theorem prime_to_p_trivial [Group E] [Finite E] (hp : p.Prime)
    (prime : Local.ProPrimeTo P p) (f : H →* E) (hf : IsLocallyConstant f)
    (exp : ∀ x, x^(p^k) = (1 : E)) : P ≤ f.ker := by
  let g := f.comp P.subtype
  have coprime : Nat.Coprime (p^k) (Nat.card g.range) :=
    (hp.coprime_iff_not_dvd.mpr (prime g (hf.comp_continuous continuous_subtype_val))).pow_left k
  intro a ha
  let x : g.range := ⟨f a,⟨⟨a,ha⟩,rfl⟩⟩
  have hpow : x^(p^k) = 1 := Subtype.ext (exp (f a))
  have div := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard x)
  rw [coprime.gcd_eq_one] at div
  have h := orderOf_eq_one_iff.mp (Nat.dvd_one.mp div)
  exact congrArg Subtype.val h

namespace Action
variable (M : Action R H) (trivial : ∀ g x, M.act g x = x) (φ τ : H)

def tameHom (z : M.cycles) : H →* Multiplicative M.M where
  toFun g := Multiplicative.ofAdd (z.val g)
  map_one' := congrArg Multiplicative.ofAdd (Inflation.cycle_one z)
  map_mul' g h := by
    rw [z.property.2,trivial]
    rfl

omit [IsTopologicalGroup H] in
lemma tameHom_lc (z : M.cycles) : IsLocallyConstant (M.tameHom trivial z) :=
  z.property.1.comp Multiplicative.ofAdd

abbrev tameRead := (M.eval φ (trivial φ)).prod (M.eval τ (trivial τ))

variable [Finite M.M]

theorem tame_bijective (hp : p.Prime) (prime : Local.ProPrimeTo P p)
    (tame : Local.PrimaryTame P φ τ p q)
    (exp : ∀ x : M.M, p ^ k • x = 0) (norm : ∀ x : M.M, q • x = x) :
    Function.Bijective (M.tameRead trivial φ τ) := by
  have kill (x : Multiplicative M.M) : x^(p^k) = 1 := by
    rw [← ofAdd_toAdd x,← ofAdd_nsmul,exp]
    rfl
  constructor
  · intro x y h
    obtain ⟨z,rfl⟩ := M.d.range.mkQ_surjective x
    obtain ⟨w,rfl⟩ := M.d.range.mkQ_surjective y
    change (z.val φ,z.val τ) = (w.val φ,w.val τ) at h
    have H := tame.unique (M.tameHom trivial z) (M.tameHom trivial w)
      (M.tameHom_lc trivial z) (M.tameHom_lc trivial w)
      (prime_to_p_trivial hp prime _ (M.tameHom_lc trivial z) kill)
      (prime_to_p_trivial hp prime _ (M.tameHom_lc trivial w) kill)
      (congrArg Multiplicative.ofAdd (Prod.mk.inj h).1)
      (congrArg Multiplicative.ofAdd (Prod.mk.inj h).2)
    exact congrArg M.cl (Subtype.ext (funext fun g => Multiplicative.ofAdd.injective
      (DFunLike.congr_fun H g)))
  · rintro ⟨a,b⟩
    have eq : Multiplicative.ofAdd a * Multiplicative.ofAdd b * (Multiplicative.ofAdd a)⁻¹ =
        (Multiplicative.ofAdd b) ^ q := by
      rw [mul_comm _ (Multiplicative.ofAdd b),mul_inv_cancel_right,← ofAdd_nsmul,norm]
    obtain ⟨f,hf,_,ha,hb⟩ := tame.realize _ _ ⟨k,kill _⟩ eq
    let z : M.cycles := ⟨fun g => (f g).toAdd,hf.comp Multiplicative.toAdd,fun g h => by
      rw [trivial]; exact congrArg Multiplicative.toAdd (map_mul f g h)⟩
    refine ⟨M.cl z,?_⟩
    change ((f φ).toAdd,(f τ).toAdd) = (a,b)
    rw [ha,hb]
    rfl

theorem at_tame [IsDomain R] [IsDiscreteValuationRing R] [CharP (ResidueField R) p]
    (hp : p.Prime) {π : R} (hπ : Irreducible π) (prime : Local.ProPrimeTo P p)
    (tame : Local.PrimaryTame P φ τ p q) (kill : ∀ x : M.M, π^k • x = 0)
    (norm : π^k ∣ (q : R)-1) : Function.Bijective (M.tameRead trivial φ τ) := by
  apply M.tame_bijective trivial φ τ hp prime tame (killed_by_residue_power hπ kill)
  intro x
  obtain ⟨a,ha⟩ := norm
  rw [← Nat.cast_smul_eq_nsmul R,← sub_eq_zero]
  have eq : ((q:R)-1) • x = 0 := by rw [ha,mul_smul,kill]
  rwa [sub_smul,one_smul] at eq

#print axioms at_tame
end Action
end NewProof.Selmer
