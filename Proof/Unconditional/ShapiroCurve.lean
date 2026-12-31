module

public import Unconditional.ShapiroSylow
public import Unconditional.ExtensionModel
public import Unconditional.EulerArithmetic
public import Unconditional.Reduction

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

def Fixes (p : ℕ) {S : Finset (FinPrime K)} (J : Subgroup ((Y).group S)) : Prop :=
  ∀ g : Γ, (Y).proj S g ∈ J → ∀ z : AlgebraicClosure K, z ^ p = 1 → g z = z

theorem fixes (c : Cross K p) {S : Finset (FinPrime K)} {J : Subgroup ((Y).group S)}
    (χ : (Y).group S →* ℤ_[p]ˣ) (eq : χ.comp ((Y).proj S) = ε)
    (h : ∀ x ∈ J, digits 1 χ x = 1) : Fixes p J := by
  intro g hg z hz
  let r := Classical.choice (rootSequence c)
  have hr : g (r.val 1) = r.val 1 := by
    have he : digits 1 ε g = 1 := by rw [← eq]; exact h _ hg
    have hg' : g (r.val 1) = r.val 1 ^ ((digits 1 ε) g).val.val := action_root c r g 1
    rw [hg',he,Units.val_one,
      ZMod.val_one'' (by rw [pow_one]; exact (Fact.out : p.Prime).one_lt.ne'),pow_one]
  have hpow : z^(p^1) = 1 := by rwa [pow_one]
  obtain ⟨i,_,hi⟩ := (r.primitive 1).eq_pow_of_pow_eq_one hpow
  rw [← hi,map_pow,hr]

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]

def Models (F K : Type) [Field F] [Field K] (p : ℕ) : Prop :=
  ∀ (S : Finset (FinPrime K)), S.Nonempty → ∀ J : Subgroup ((places K).group S),
    IsOpen (J : Set ((places K).group S)) → Fixes p J → Nonempty (Extension.Model F K p J)

def ScalarEstimate (F : Type) [Field F] (p : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc F) E] [FunctionField F E], Cross E p →
    (∃ z : E, IsPrimitiveRoot z p) → ∀ S : Finset (FinPrime E), S.Nonempty →
    Upper (trivial ((places E).group S) p)

omit [Finite F] [Algebra (RatFunc F) K] [FunctionField F K] in
theorem all_euler (c : Cross K p) (mod : Models F K p) (scalar : ScalarEstimate F p)
    (s : SlowTower K p) : EulerIdentity K p := by
  intro S hn T j fin kill
  haveI := Lim.Facts.compact S
  obtain ⟨χ,hχ,eq⟩ := EulerGrowth.cyclo c S
  obtain ⟨J,op,idx,mu,ps⟩ := open_sylow T (digits 1 χ) (ff_digits_lc hχ 1)
  obtain ⟨M⟩ := mod S hn J op (fixes c χ eq mu)
  obtain ⟨W,hi,card⟩ := cosets J op M.e M.ce M.cs
  have base' := scalar M.E M.cross M.root M.T M.ne
  let A := T.restrict W.i W.ci
  have ha : PAction p A := by
    intro h
    obtain ⟨n,hn'⟩ := ps (W.i h) (by rw [hi]; exact (M.e h).property)
    exact ⟨n,by change T.act (W.i _) = _; rwa [map_pow]⟩
  haveI : Finite A.M := fin
  have hb := W.upper_induced base' A (j:=j) kill ha
  have cop : (Nat.card W.X).Coprime (p^j) := by
    rw [card]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr idx).symm.pow_right j
  obtain ⟨r,hr⟩ := W.retract T cop kill
  have lower' (U : Selmer.Action ℤ ((Y).group S)) (hs : Small U) (hu : ∀ x : U.M, p^j • x = 0) :
      ratio U ≤ 1 := lower U hs hu (s S hn U j hs.fin hu)
  have up := summand (W.diagonal T) r hr hb (fun sm =>
    lower' _ sm (kill_cok _ _ (W.ind_kill A _ kill)))
  exact ⟨up.small.fin1,(up.small.euler (le_antisymm (lower' T up.small kill) up.le)).balance⟩

#print axioms all_euler
end GlobalProof.FF.Shapiro
end
