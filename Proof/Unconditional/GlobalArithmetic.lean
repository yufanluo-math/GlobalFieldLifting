module

public import Unconditional.GlobalFacts
public import Unconditional.GlobalSynthesis

@[expose] public section


/-!
# Elimination of the two degree-three hypotheses for the curve

Each local Frobenius acts on the p-power roots by the norm of the
prime, an integer greater than one. This applies equally to p = 2
and does not require a fixed choice of full constant field.
-/
noncomputable section
namespace GlobalProof.FF.Lim.Facts
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize GlobalProof.FF.GlobalLong
open ValuativeRel
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {L : ∀ a : Point K, LocalModel a}
  {r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "loc[" S "," f "]" => place (Y) S f
local notation "hc[" S "," f "]" => NewProof.Selmer.Standard.continuous (Y) S f
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

variable (h : Facts L r) (c : Cross K p) (M : Frame K)

include c M in
theorem large_character (S : Finset (FinPrime K)) (f : FinPrime K → Γ)
    (χ : (Y).group S →* ℤ_[p]ˣ) (hχ : χ.comp ((Y).proj S) = ε) :
    LargeCharacter loc[S,f] χ := by
  intro v
  let φ := M.φ (base v.val)
  have he : χ (loc[S,f] v φ) = ε φ.val :=
    DFunLike.congr_fun (ff_twist_eq f hχ v) φ
  have hn : (χ (loc[S,f] v φ)).val = (GlobalProof.FF.norm v.val : ℤ_[p]) := by
    rw [he]
    exact cyclo_frob c _ φ (M.frobenius _)
  refine ⟨φ,?_⟩
  intro n pos eq
  have e := congrArg Units.val eq
  rw [Units.val_pow_eq_pow_val,hn,Units.val_one,← Nat.cast_pow] at e
  apply (one_lt_pow₀ (M.norm_gt v.val) pos.ne').ne'
  exact_mod_cast e

include h c M in
theorem compactThree (S : Finset (FinPrime K)) (hn : S.Nonempty)
    (f : FinPrime K → Γ) (χ : (Y).group S →* ℤ_[p]ˣ) (hχ : χ.comp ((Y).proj S) = ε)
    (T D' : Selmer.Action ℤ ((Y).group S)) (j : ℕ) (e : FiniteDual T D' χ j)
    [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)) :
    Nonempty (H3 loc[S,f] hc[S,f] T ht ≃+ Char D'.H0) := by
  obtain ⟨β,_,_,tate',du⟩ := h.data
  let inv (v : S) := trace L r β (base v.val) (f v.val)
  have cont : Continuous χ := by
    apply ((Y).quotient S).continuous_iff.mpr
    change Continuous (χ.comp ((Y).proj S))
    rw [hχ]
    exact cyclotomicCharacter.continuous p K (AlgebraicClosure K)
  have laws (v : S) :
      LocalTate (localGroup v.val) ℤ (χ.comp (loc[S,f] v)) (inv v) := by
    rw [ff_twist_eq f hχ v]
    apply tate (L (base v.val)).comparison c r (β (base v.val))
    intro A B n a
    exact tate' v.val A B n a (away c _) (order_local c _ n a.finiteT a.torsionT)
      (isCartier r a (MonoidHom.id _) ((Y).loc v.val) c (MonoidHom.ext fun _ => rfl))
  have pair : AdditiveCups loc[S,f] hc[S,f] inv ℤ χ := by
    intro A B n a _ _ hA
    have cover (v : FinPrime K) : v ∈ S ↔ ∃ w : S, (base w.val).v = v := by
      exact ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,fun ⟨w,hw⟩ => hw ▸ w.property⟩
    obtain ⟨d⟩ := du S hn S (fun w => base w.val) Subtype.val_injective cover
      (fun w => f w.val) loc[S,f] hc[S,f] (fun _ _ => rfl) χ cont hχ A B n a
      (eligible S A c hn n a.finiteT a.torsionT) (eligible S B c hn n a.finiteD a.torsionD)
      (isCartier r a ((Y).proj S) (MonoidHom.id Γ) c hχ) hA
    exact ⟨Duality.additive loc[S,f] hc[S,f] inv A B hA cont a d⟩
  haveI : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  haveI := compact S
  haveI : ∀ v : S, CompactSpace (localGroup v.val) :=
    fun v => decomposition_compact K (base v.val).w
  obtain ⟨w⟩ := degree_three loc[S,f] hc[S,f] cont laws
    (fun v => h.localAllEuler c v.val j) (large_character c M S f χ hχ)
    (h.allEuler c S hn) pair e ht
  exact ⟨(compareAdd loc[S,f] hc[S,f] T ht).symm.trans w⟩

include h c in
theorem arithmetic (F₀ : Type) [Field F₀] [Finite F₀]
    [Algebra (RatFunc F₀) K] [FunctionField F₀ K] : Arithmetic L r := by
  obtain ⟨M,_⟩ := normalizedFrame F₀ c L r
  exact {
    data := h.data
    localEuler := h.localEuler
    globalEuler := h.globalEuler
    compactThree := fun S hn f χ hχ A B j a _ _ _ =>
      h.compactThree c M S hn f χ hχ A B j a
    high := fun S hn A j fin k _ => h.high c S hn A j fin k }

#print axioms large_character
#print axioms compactThree
#print axioms arithmetic
#check arithmetic
end GlobalProof.FF.Lim.Facts
end
