module

public import Unconditional.ShapiroPair
public import Unconditional.BrauerScalarBound
public import Unconditional.ExtensionCompatible

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
set_option Elab.async false
set_option maxRecDepth 15500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 205000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

open NewProof.Selmer.Standard.Compact LiftingAudit.FiniteSelmerExactCount
variable {S : Finset (FinPrime K)}
    (L : ∀ a : Point K, LocalModel a) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (c : Cross K p) {j : ℕ} {χ : (GlobalProof.FF.places K).group S →* ℤ_[p]ˣ} (cχ : Continuous χ)
    (eq : χ.comp ((GlobalProof.FF.places K).proj S) = NewProof.Local.cyclotomic K (AlgebraicClosure K) p)
    {A B : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)} (e : FiniteDual A B χ j)
local notation "l" => place (Y) S (fun _ => 1)
local notation "hl" => NewProof.Selmer.Standard.continuous (Y) S (fun _ => 1)

include L r eq cχ c e in
theorem tuple_bound : Nat.card (Tuple₂ l hl A) ≤ Nat.card B.M ^ S.card := by
  haveI := e.finiteD
  unfold Tuple₂
  rw [Nat.card_pi]
  have card : Nat.card B.M ^ S.card = ∏ _ : S, Nat.card B.M := by simp
  rw [card]
  refine Finset.prod_le_prod' ?_
  intro i _
  have he : χ.comp ((l) i) = (ε).comp ((Y).loc i.val) := ff_twist_eq (fun _ => 1) eq i
  let a := localDual e ((l) i) ((hl) i) _ he
  haveI := a.finiteD
  haveI : CompactSpace (localGroup i.val) := decomposition_compact K (base i.val).w
  have h := local_upper (EulerGrowth.tate c L r i.val) (all_local c L i.val j) a
    (he ▸ cχ.comp ((hl) i) : Continuous ((ε).comp ((Y).loc i.val)))
  rw [char_card] at h
  exact h.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

include c eq r in
theorem character_one {ζ : K} (hz : IsPrimitiveRoot ζ p) (g : (Y).group S) :
    digits 1 χ g = 1 := by
  obtain ⟨h,rfl⟩ := ((Y).quotient S).surjective g
  have ht := Kummer.digits_one c r hz h
  rw [← eq] at ht
  exact ht

theorem card_invariants {G : Type} [Group G] [TopologicalSpace G] (T : Selmer.Action ℤ G)
    (ht : ∀ g x, T.act g x = x) : Nat.card T.H0 = Nat.card T.M :=
  Nat.card_congr (Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun x => ⟨⟨x,(T.invariant_iff _).mpr (fun g => ht g x)⟩,rfl⟩⟩)

theorem card_dual (e' : FiniteDual A B χ j) : Nat.card B.M = Nat.card A.M := by
  haveI := e'.finiteT
  refine (Nat.card_congr (Equiv.ofBijective _ e'.perfect)).trans ?_
  exact char_card A.M

theorem fixed_dual (e' : FiniteDual A B χ j)
    (one : ∀ g, digits j χ g = 1) (triv : ∀ g x, A.act g x = x) :
    Nat.card B.H0 = Nat.card B.M := by
  apply card_invariants
  intro g y
  apply e'.perfect.1
  apply AddMonoidHom.ext
  intro x
  change e'.e.pair x (B.act g y) = e'.e.pair x y
  have a := e'.twist g x y
  rw [triv] at a
  rw [a]
  change (digits j χ g).val.val • e'.e.pair x y = _
  rw [one,← map_one (digits j χ)]
  change cycloRep j (χ 1) • e'.e.pair x y = _
  rw [map_one]
  exact scalar_one (by rw [← map_nsmul,e'.torsionD,map_zero] : p^j • (e'.e.pair x y) = 0)

#print axioms tuple_bound
#print axioms fixed_dual
end GlobalProof.FF.Shapiro
end
