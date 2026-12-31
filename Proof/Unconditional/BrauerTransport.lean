module

public import GlobalProof.CheboRestrict
public import GlobalProof.ProlongFinite
public import GlobalProof.CGApproximation

@[expose] public section


/-! Restriction and transport of primes. Normalized orders scale by
one positive integer on the base field. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField IsLocalRing
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 770000
variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [IsFunctionField k K] [IsFunctionField k E]

theorem ord_zpow (v : Place k K) (x : K) (n : ℤ) :
    v.ord (x^n) = n * v.ord x := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast,zpow_natCast,v.ord_pow]
  | negSucc m =>
    rw [zpow_negSucc,v.ord_inv,v.ord_pow]
    simp only [Int.negSucc_eq,neg_mul,Nat.cast_add,Nat.cast_one]

theorem scale_order (v : Place k K) (w : Place k E) (f : K →+* E)
    (he : ∀ x, f x ∈ w.ring ↔ x ∈ v.ring) :
    ∃ e : ℤ, 0 < e ∧ ∀ x, w.ord (f x) = e * v.ord x := by
  have nn (x : K) (hx : x ≠ 0) : 0 ≤ w.ord (f x) ↔ 0 ≤ v.ord x := by
    rw [w.ord_nonneg_iff ((map_ne_zero f).mpr hx),v.ord_nonneg_iff hx,he]
  obtain ⟨π,hπ⟩ := v.exists_ord_eq_one
  have nz : π ≠ 0 := by rintro rfl; simp at hπ
  refine ⟨w.ord (f π),?_,?_⟩
  · have h := nn π⁻¹ (inv_ne_zero nz)
    rw [map_inv₀,w.ord_inv,v.ord_inv,hπ] at h
    omega
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let y := x / π ^ (v.ord x)
  have hy : y ≠ 0 := div_ne_zero hx (zpow_ne_zero _ nz)
  have he' : v.ord y = 0 := by
    rw [show y = x / π ^ (v.ord x) from rfl,v.ord_div hx (zpow_ne_zero _ nz),ord_zpow,hπ,mul_one,sub_self]
  have h₁ := nn y hy
  have h₂ := nn y⁻¹ (inv_ne_zero hy)
  rw [map_inv₀,w.ord_inv,v.ord_inv] at h₂
  have ht : w.ord (f y) = 0 := by omega
  unfold y at ht
  rw [map_div₀,map_zpow₀,w.ord_div ((map_ne_zero f).mpr hx)
    (zpow_ne_zero _ ((map_ne_zero f).mpr nz)),ord_zpow,sub_eq_zero] at ht
  exact ht.trans (mul_comm _ _)

theorem preserve_order (v : Place k K) (w : Place k E) (f : K →+* E)
    (he : ∀ x, f x ∈ w.ring ↔ x ∈ v.ring)
    (one : ∃ x, w.ord (f x) = 1) : ∀ x, w.ord (f x) = v.ord x := by
  obtain ⟨e,hp,hs⟩ := scale_order v w f he
  obtain ⟨x,hx⟩ := one
  have h : e ∣ 1 := ⟨v.ord x,hx.symm.trans (hs x)⟩
  have e1 := Int.eq_one_of_dvd_one hp.le h
  intro y
  rw [hs,e1,one_mul]

variable [Algebra K E] [IsScalarTower k K E]
section
omit [IsFunctionField k K] [IsFunctionField k E]

def turn (g : Gal(E/K)) (w : Place k E) : Place k E where
  ring := w.ring.comap g.toRingHom
  ne_top := by
    intro h
    apply w.ne_top
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := g.surjective x
    exact (show y ∈ w.ring.comap g.toRingHom by rw [h]; exact ValuationSubring.mem_top _)
  algebraMap_mem a := by
    change g (algebraMap k E a) ∈ w.ring
    rw [IsScalarTower.algebraMap_apply k K E,g.commutes,← IsScalarTower.algebraMap_apply k K E]
    exact w.algebraMap_mem _

@[simp]
theorem turn_identity (w : Place k E) : turn (1 : Gal(E/K)) w = w := by
  apply Place.ext
  exact ValuationSubring.ext _ _ (fun _ => Iff.rfl)

theorem turn_mul (g h : Gal(E/K)) (w : Place k E) : turn (g*h) w = turn h (turn g w) := by
  apply Place.ext
  exact ValuationSubring.ext _ _ (fun _ => Iff.rfl)

end

omit [IsFunctionField k K] in
theorem ord_turn (g : Gal(E/K)) (w : Place k E) (x : E) :
    (turn g w).ord x = w.ord (g x) := by
  obtain ⟨t,ht⟩ := w.exists_ord_eq_one
  exact (preserve_order (turn g w) w g.toRingHom (fun _ => Iff.rfl)
    ⟨g.symm t,by change w.ord (g (g.symm t)) = 1; rw [g.apply_symm_apply,ht]⟩ x).symm

#print axioms preserve_order
#print axioms ord_turn
end GlobalProof.FF.Brauer
end
