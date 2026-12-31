module

public import GlobalProof.Units
public import GlobalProof.Frob
public import GlobalProof.Reductions

@[expose] public section


/-!
# Section 2 over a function field

The indexing set has only nontrivial valuation rings. For a finite
p-primary module the common exponent is obtained from the pointwise
condition. Both actions descend to the actual quotient used in the
duality argument, and the order is a unit in the same ring of S-integers.
-/
noncomputable section
namespace GlobalProof.FF
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 11000
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 170000
variable {K : Type} [Field K] {p : ℕ}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

def finitePrimes (S : Finset (FinPrime K)) : Finset (Prime K) :=
  S.map ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

theorem mem_finitePrimes (v : FinPrime K) (S : Finset (FinPrime K)) :
    (Sum.inl v : Prime K) ∈ finitePrimes S ↔ v ∈ S := by
  constructor
  · intro h
    obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp h
    change (Sum.inl w : Prime K) = Sum.inl v at eq
    exact (show w = v from Sum.inl.inj eq) ▸ hw
  · exact fun h => Finset.mem_map.mpr ⟨v,h,rfl⟩

theorem admissible_finite {H : Type} [Group H] (c : Cross K p)
    (ρ : Γ →* H) (S : Finset (FinPrime K)) :
    Admissible p ρ (finitePrimes S) ↔ S.Nonempty ∧ ∀ v ∉ S, Unramified ρ v := by
  refine Iff.trans (admissible_iff (ρ := ρ) (S := finitePrimes S) c.1 c.2) ?_
  constructor
  · rintro ⟨⟨u,hu⟩,h⟩
    obtain ⟨v,hv,_⟩ := Finset.mem_map.mp hu
    exact ⟨⟨v,hv⟩,fun w hw => h w (mt (mem_finitePrimes w S).mp hw)⟩
  · rintro ⟨⟨v,hv⟩,h⟩
    exact ⟨⟨Sum.inl v,(mem_finitePrimes v S).mpr hv⟩,
      fun w hw => h w (mt (mem_finitePrimes w S).mpr hw)⟩

theorem admissible_support {H : Type} [Group H] (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) {ρ : Γ →* H} (hc : IsLocallyConstant ρ)
    (T : Finset (FinPrime K)) :
    ∃ S : Finset (FinPrime K), T ⊆ S ∧ Admissible p ρ (finitePrimes S) := by
  obtain ⟨v⟩ := GlobalProof.nonempty_prime F (K:=K)
  let B := finite_ramification_lc F (ρ:=ρ) hc
  let S := insert v (T ∪ B.toFinset)
  refine ⟨S,fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h),
    (admissible_finite ⟨positive_char F K,hne⟩ ρ S).mpr ⟨Finset.insert_nonempty _ _,?_⟩⟩
  intro w hw
  by_contra bad
  exact hw (Finset.mem_insert_of_mem (Finset.mem_union_right _ (B.mem_toFinset.mpr bad)))

variable {V : Type} [AddCommGroup V] [Finite V]
    {ρ : Gal(AlgebraicClosure K/K) →* Multiplicative (AddAut V)}

theorem module_exponent (hV : ∀ x : V, ∃ e : ℕ, (p ^ e) • x = 0) :
    ∃ a : ℕ, ∀ x : V, (p ^ a) • x = 0 := by
  let : Fintype V := Fintype.ofFinite _
  choose e he using hV
  let a := Finset.univ.sup e
  refine ⟨a,fun x => ?_⟩
  have le : e x ≤ a := Finset.le_sup (f := e) (Finset.mem_univ x)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le le
  rw [hb,Nat.add_comm,pow_add,mul_smul,he x,smul_zero]

theorem module_duality_inputs (c : Cross K p) (hp : p.Prime)
    (hc : IsLocallyConstant ρ) (hV : ∀ x : V, ∃ e : ℕ, (p ^ e) • x = 0)
    (S : Finset (FinPrime K)) (hn : S.Nonempty) (hs : ∀ v ∉ S, Unramified ρ v) :
    IsUnit (Nat.card V : sIntegers (finitePrimes S)) ∧
    ∃ (a : ℕ) (A : (Y).group S →* Multiplicative (AddAut V))
      (B : (Y).group S →* Multiplicative
        (AddAut (V →+ Additive (rootsOfUnity (p^a) (AlgebraicClosure K))))),
      (∀ x : V, (p^a) • x = 0) ∧ IsLocallyConstant A ∧ IsLocallyConstant B ∧
      A.comp ((Y).proj S) = ρ ∧ B.comp ((Y).proj S) = cartier ρ (p^a) := by
  have ad := (admissible_finite c ρ S).mpr ⟨hn,hs⟩
  obtain ⟨a,ha⟩ := module_exponent hV
  let : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hd := cartier_lc hc (p^a)
  have un := (admissible_finite c (cartier ρ (p^a)) S).mp (Admissible.cartierDual (ρ:=ρ) ad hp a)
  have sρ : (Y).Supported S ρ := support_all.mpr hs
  have sc : (Y).Supported S (cartier ρ (p^a)) := support_all.mpr un.2
  exact ⟨Admissible.order_unit (ρ := ρ) ad hp c.2 hV,a,
    (Y).descend S ρ (hc.isClosed_fiber 1) sρ,
    (Y).descend S (cartier ρ (p^a)) (hd.isClosed_fiber 1) sc,ha,
    (Y).descend_lc S ρ hc sρ,
    (Y).descend_lc S _ hd sc,rfl,rfl⟩

#print axioms admissible_finite
#print axioms admissible_support
#print axioms module_exponent
#print axioms module_duality_inputs
end GlobalProof.FF
end
