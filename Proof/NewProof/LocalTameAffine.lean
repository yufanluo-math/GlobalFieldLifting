module

public import NewProof.LocalTameGenerators

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite test quotients. Translation by one detects the inertia
exponent and multiplication by q realizes the required conjugation.
A separate cyclic quotient detects the Frobenius exponent. -/
noncomputable section
namespace NewProof.Local.TameWords

def step (N : ℕ) : Equiv.Perm (ZMod N) := Equiv.addLeft 1

theorem step_pow (N n : ℕ) (x : ZMod N) : ((step N)^n) x = n + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change 1 + (n+x) = _
    rw [← add_assoc,Nat.cast_succ,add_comm 1]

theorem step_dvd {N n : ℕ} (h : N ∣ n) : (step N)^n = 1 := by
  apply Equiv.Perm.ext
  intro x
  rw [step_pow,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_add]
  rfl

theorem step_congr {N n m : ℕ} (h : (step N)^n = (step N)^m) : n ≡ m [MOD N] := by
  have he := DFunLike.congr_fun h (0:ZMod N)
  rwa [step_pow,step_pow,add_zero,add_zero,ZMod.natCast_eq_natCast_iff] at he

theorem affine {q N : ℕ} (h : q.Coprime N) :
    (ZMod.unitOfCoprime q h).mulLeft * step N * (ZMod.unitOfCoprime q h).mulLeft⁻¹ =
      (step N)^q := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.Perm.ext
  intro x
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step_pow]
  change (ZMod.unitOfCoprime q h).val * (1 + x) = q + (ZMod.unitOfCoprime q h).val * x
  rw [mul_add,mul_one,ZMod.coe_unitOfCoprime]

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] {P H : Subgroup G} [P.Normal] {φ τ : G} {p q : ℕ}
  (g : Generators P H φ τ p) (u : PrimaryTame P φ τ p q)

include u in
theorem inertia_test (hq : p.Coprime q) [Fact p.Prime] (r : ℕ) :
    ∃ (A : H →* Equiv.Perm (ZMod (g.d*p^r))), IsLocallyConstant A ∧
      P.comap H.subtype ≤ A.ker ∧
      ∀ a b : ℕ, A g.t ^ a = A g.t ^ b → a ≡ b [MOD p^r] := by
  let N := g.d*p^r
  let : NeZero N := ⟨(Nat.mul_pos g.dpos (pow_pos (Fact.out : p.Prime).pos _)).ne'⟩
  have hd : N ∣ p^(g.k+r) := by rw [pow_add]; exact Nat.mul_dvd_mul g.dvd (dvd_refl _)
  have cop := Nat.Coprime.of_dvd_right hd (hq.symm.pow_right _)
  obtain ⟨A,ha,hp,_,ht⟩ := u.realize _ _ ⟨_,step_dvd hd⟩ (affine cop)
  refine ⟨A.comp H.subtype,ha.comp_continuous continuous_subtype_val,
    fun _ h => hp h,?_⟩
  intro a b he
  change A g.t.val ^ a = A g.t.val ^ b at he
  rw [(g.map A hp).2,ht,← pow_mul,← pow_mul] at he
  exact Nat.ModEq.mul_left_cancel' g.dpos.ne' (step_congr he)

include u in
theorem degree_test {m : ℕ} (hm : 0 < m) :
    ∃ (A : H →* Equiv.Perm (ZMod (g.a*m))), IsLocallyConstant A ∧
      P.comap H.subtype ≤ A.ker ∧ A g.t = 1 ∧
      ∀ a b : ℕ, A g.f ^ a = A g.f ^ b → a ≡ b [MOD m] := by
  let : NeZero (g.a*m) := ⟨(Nat.mul_pos g.apos hm).ne'⟩
  obtain ⟨A,ha,hp,hf,ht⟩ := u.realize (step (g.a*m)) 1 ⟨0,one_pow _⟩ (by simp)
  refine ⟨A.comp H.subtype,ha.comp_continuous continuous_subtype_val,
    fun _ h => hp h,?_,?_⟩
  · change A g.t.val = 1
    rw [(g.map A hp).2,ht,one_pow]
  · intro a b he
    change A g.f.val ^ a = A g.f.val ^ b at he
    rw [(g.map A hp).1,ht,hf,one_zpow,one_mul,← pow_mul,← pow_mul] at he
    exact Nat.ModEq.mul_left_cancel' g.apos.ne' (step_congr he)

end NewProof.Local.TameWords
