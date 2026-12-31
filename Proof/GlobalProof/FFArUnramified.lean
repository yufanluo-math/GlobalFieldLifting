module

public import GlobalProof.FFArInputs

@[expose] public section


/-!
# Unramified cups at all primes of the curve

The mod p^j digits are locally constant by continuity of the p-adic
character. The cup of two classes vanishing on inertia is zero by the
procyclic quotient argument of NewProof.Selmer.Standard.vanish_cup.
-/
noncomputable section
namespace GlobalProof
open NewProof NewProof.Selmer NewProof.Selmer.Standard
set_option maxRecDepth 8500
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 68000
variable {Γ P R : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {L : P → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] {p : ℕ} [Fact p.Prime] [CommRing R]
  {Y : Places Γ L} {u : Γ →* ℤ_[p]ˣ}
  {S : Finset P} (f : P → Γ) {χ : Y.group S →* ℤ_[p]ˣ}

local notation "loc" => place Y S f
local notation "hc" => Standard.continuous Y S f

omit [∀ v, IsTopologicalGroup (L v)] in
theorem ff_twist_eq (hχ : χ.comp (Y.proj S) = u) (v : S) :
    χ.comp (loc v) = u.comp (Y.loc v.val) := by
  apply DFunLike.ext
  intro x
  change χ (Y.localMap S v.val (f v.val) x) = u (Y.loc v.val x)
  rw [Places.local_apply,map_mul,map_mul,map_inv,mul_comm _ (χ (Y.proj S _)),
    mul_inv_cancel_right,← MonoidHom.comp_apply,hχ]

omit [IsTopologicalGroup Γ] in
theorem ff_digits_lc (cu : Continuous u) (r : ℕ) : IsLocallyConstant (digits r u) := by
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
  have h' := h.comp_continuous (Units.continuous_val.comp cu)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [h'.eventually_eq x] with y hy
  exact Units.ext hy

theorem FFInertia.unram_pair (A : FFInertia Y u)
    (T D : Action R (Y.group S)) {j : ℕ}
    (e : FiniteDual T D χ j) (hχ : χ.comp (Y.proj S) = u) (v : S)
    {inv : (L v → L v → RationalCircle) → RationalCircle}
    (law : LocalTate (L v) R (u.comp (Y.loc v)) inv)
    (t : Pairing R (atLocal loc hc T v).H1 (atLocal loc hc D v).H1 RationalCircle)
    (formula : CupFormula (T := atLocal loc hc T v) (D := atLocal loc hc D v)
      (fun a b => e.e.pair a b) inv t) :
    UnramifiedCup (T := atLocal loc hc T v) (D := atLocal loc hc D v) (Y.inertia v) t := by
  obtain ⟨φ,hφ⟩ := A.frobenius v
  let el := localDual e (loc v) (hc v) _ (ff_twist_eq f hχ v)
  have lc := ff_digits_lc (u := u.comp (Y.loc v)) (A.continuous.comp (Y.continuous v)) j
  exact @vanish_cup R (L v) _ _ _ _ _ p j _ _ (Y.inertia v)
    (A.normal v) (inferInstanceAs (IsTopologicalGroup (L v))) (A.compact v)
    φ hφ el lc (A.unramified v) inv law.boundaries t formula

#print axioms FFInertia.unram_pair
end GlobalProof
end
