module

public import GlobalProof.AdmissibleModules
public import GlobalProof.CartierCoordinates
public import GlobalProof.FiniteDuality

@[expose] public section


/-!
# Checking the coefficient hypotheses for every application of duality

The action on the absolute Galois group is the inflation of the actual
action on the restricted quotient. The same root sequence identifies
the two duals in the local and global pairings.
-/
noncomputable section
namespace GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Normalize
open Filter Topology IsLocalRing
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 15000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

section
variable (S : Finset (FinPrime K)) (T : Selmer.Action ℤ ((GlobalProof.FF.places K).group S))

def inflate : Γ →* Multiplicative (AddAut T.M) where
  toFun g := Multiplicative.ofAdd (T.act ((Y).proj S g)).toAddEquiv
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

theorem inflate_lc (fin : Finite T.M) : IsLocallyConstant (inflate S T) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ f : Γ in 𝓝 g, ∀ x : T.M, T.act ((Y).proj S f) x = T.act ((Y).proj S g) x :=
    Filter.eventually_all.mpr (fun x =>
      ((T.lc x).comp_continuous ((Y).quotient S).continuous).eventually_eq g)
  filter_upwards [h] with f hf
  exact Multiplicative.toAdd.injective (AddEquiv.ext hf)

theorem inflate_unramified : ∀ v ∉ S, Unramified (inflate S T) v := by
  apply support_all.mp
  intro v hv x hx
  change Multiplicative.ofAdd (T.act ((Y).proj S ((Y).loc v x))).toAddEquiv = 1
  rw [(Y).kill S v hv x hx,map_one]
  rfl

def Eligible (p : ℕ) : Prop :=
  Admissible p (inflate S T) (finitePrimes S) ∧ IsUnit (Nat.card T.M : sIntegers (finitePrimes S))

theorem eligible (c : Cross K p) (hn : S.Nonempty) (j : ℕ)
    (fin : Finite T.M) (kill : ∀ x : T.M, p^j • x = 0) : Eligible S T p := by
  have h := inflate_unramified S T
  exact ⟨(admissible_finite c _ S).mpr ⟨hn,h⟩,
    (module_duality_inputs c Fact.out (inflate_lc S T fin) (fun x => ⟨j,kill x⟩) S hn h).1⟩

end

theorem order_local (c : Cross K p) (v : FinPrime K) {A : Type} [AddCommGroup A]
    (j : ℕ) (fin : Finite A) (kill : ∀ x : A, p^j • x = 0) : IsUnit (Nat.card A : v.val) := by
  have h : IsPGroup p (Multiplicative A) := fun x => ⟨j,congrArg Multiplicative.ofAdd (kill x.toAdd)⟩
  obtain ⟨n,hn⟩ := h.exists_card_eq
  change Nat.card A = p^n at hn
  rw [hn,Nat.cast_pow]
  have hp : IsUnit (p : v.val) := notMem_maximalIdeal.mp
    (fun h => c.2 ((residueChar_eq c.1 v).symm.trans ((above_iff Fact.out v).mpr h)))
  exact hp.pow n

variable {H G : Type} [Group H] [Group G] [TopologicalSpace G]
  (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
  {T D : Selmer.Action ℤ G} {χ : G →* ℤ_[p]ˣ} {j : ℕ}
  (e : FiniteDual T D χ j) (l : H →* G) (u : H →* Gal(AlgebraicClosure K/K))

/-- The evaluation pairing is the one used to compute cup products. -/
def IsCartier : Prop :=
  ∃ ι : D.M ≃+ (T.M →+ Additive (rootsOfUnity (p^j) Ω)),
    (∀ x : T.M, ∀ y : D.M, (ι y x).toMul.val.val = r.read (e.e.pair x y)) ∧
    ∀ g : H, ∀ x : T.M, ∀ y : D.M,
      ι (D.act (l g) y) x = rootMap (p^j) (u g) (ι y (T.act (l g)⁻¹ x))

theorem isCartier (c : Cross K p) (eq : χ.comp l = (ε).comp u) : IsCartier r e l u := by
  refine ⟨cartierEquiv r e,fun _ _ => rfl,?_⟩
  intro g x y
  have h := cartier_equivariance r c e (l g) (u g) (DFunLike.congr_fun eq g)
    (T.act (l g)⁻¹ x) y
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
  exact h

#print axioms inflate_unramified
#print axioms eligible
#print axioms order_local
#print axioms isCartier
end GlobalProof.FF.Lim
end
