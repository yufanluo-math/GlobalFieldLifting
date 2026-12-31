module

public import Unconditional.EulerCompositum
public import Unconditional.EulerRational

@[expose] public section


/-!
# A family of finite extensions with a rational prime

For a splitting field L, choose a power n of Frobenius fixing L.
Adjoining constants of degree dnm simultaneously gives a rational
prime, includes the degree-m constants, and costs at most dnm in
the relative degree. Here d is the degree of the chosen prime.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K


private theorem pow_field {q m N : ℕ} (h : m ∣ N) {x : Ω} (hx : x ^ (q ^ m) = x) :
    x ^ (q ^ N) = x := by
  obtain ⟨t,rfl⟩ := h
  rw [pow_mul]
  induction t with
  | zero => rw [pow_zero,pow_one]
  | succ t ih => rw [pow_succ,pow_mul,ih,hx]

variable (F : Type) [Field F] [Finite F] [Algebra F K] [IsFunctionField F K]
  (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]

include F₀ in
theorem with_extension (L : IntermediateField K Ω) [FiniteDimensional K L]
    {a : Point K} {σ : D a} (hf : ArithmeticFrobenius a σ) {n : ℕ} (hn : 0 < n)
    (fix : σ.val ^ n ∈ L.fixingSubgroup) (m : ℕ) [NeZero m] {R : Prop}
    (prove : ∀ (M : IntermediateField K Ω) [FiniteDimensional K M],
      L ≤ M → finrank K M ≤ finrank K L * (intrinsicPrime F a.v).deg * n * m →
      (∀ x : Ω, x^(Nat.card F ^ m) = x → x ∈ M) →
      ∀ (k : Type) [Field k] [Finite k] [Algebra F k] [Algebra k M] [IsScalarTower F k M]
        (P : Place k M), P.deg = 1 →
        ∀ (f : L →ₐ[F] M), (∀ z, f (algebraMap K L z) = algebraMap K M z) →
          IntermediateField.adjoin k (Set.range f) = ⊤ → R) : R := by
  let d := (intrinsicPrime F a.v).deg
  let N := d * (n*m)
  haveI : NeZero N := ⟨(Nat.mul_pos (intrinsicPrime F a.v).deg_pos
    (Nat.mul_pos hn (NeZero.pos m))).ne'⟩
  let ℓ := ringChar F
  letI : Fact ℓ.Prime := ⟨CharP.prime_ringChar F⟩
  letI : Fintype F := Fintype.ofFinite F
  let k := FiniteField.Extension F ℓ N
  let i : k →ₐ[F] Ω := IsAlgClosed.lift
  have hr : finrank F k = N := FiniteField.finrank_extension F ℓ N
  have hc : Nat.card k = Nat.card F ^ N := by
    rw [Module.natCard_eq_pow_finrank (K:=F),hr]
  obtain ⟨M,fd,bd,hL,hi,hm⟩ := compositum_data L i
  have hb : finrank K M ≤ finrank K L * d * n * m := by
    simpa only [hr,N,Nat.mul_assoc] using bd
  have hM : ∀ x : Ω, x^(Nat.card F ^ m) = x → x ∈ M := by
    letI : Algebra k Ω := i.toRingHom.toAlgebra
    intro x hx
    have hy : x ^ Nat.card k = x := by
      rw [hc]
      exact pow_field (dvd_mul_of_dvd_right (dvd_mul_left m n) d) hx
    obtain ⟨y,rfl⟩ := GroundTheory.LocalField.mem_range_of_pow_card_eq_self hy
    exact hi y
  have fixed : σ.val ^ (n*m) ∈ M.fixingSubgroup := by
    apply fixes_compositum L M i hm
    · rw [pow_mul]
      exact L.fixingSubgroup.pow_mem fix m
    intro y
    apply fixes_constants F F₀ hf (n*m) N rfl
    letI : Fintype k := Fintype.ofFinite k
    rw [← hc,Nat.card_eq_fintype_card,← map_pow,FiniteField.pow_card]
  let j := into_field i M hi
  letI : Algebra k M := j.toRingHom.toAlgebra
  letI : IsScalarTower F k M := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have hcard : Nat.card k = norm a.v ^ (n*m) := by
    rw [hc,Brauer.norm_degree F,← pow_mul]
  obtain ⟨P,hP⟩ := rational_prime hf (n*m) M k hcard fixed
  exact prove M hL hb hM k P hP ((IntermediateField.inclusion hL).restrictScalars F)
    (fun _ => rfl) (constant_generation L M i hL hi hm)

#print axioms with_extension

end GlobalProof.FF.EulerGrowth
end
