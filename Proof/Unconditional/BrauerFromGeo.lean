module

public import Unconditional.BrauerRootZero

@[expose] public section


/-! Scalar reciprocity on the actual quotient unramified off S.
Only the geometric splitting theorem remains as input. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number NewProof.Selmer NewProof.Selmer.Standard
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 105000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {S : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

theorem inflate_closed {χ : (Y).group S →* ℤ_[p]ˣ} (cχ : Continuous χ)
    (hχ : χ.comp ((Y).proj S) = ε) (j : ℕ)
    (z : (Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cχ j)).Z2) :
    Closed (digits j ε) (fun g h => z.val ((Y).proj S g) ((Y).proj S h)) := by
  intro g h t
  let q := (Y).proj S
  have e := z.property.2 (q g) (q h) (q t)
  have he : χ (q g) = ε g := DFunLike.congr_fun hχ g
  change z.val (q g) (q h) + z.val (q g*q h) (q t) =
    PadicInt.toZModPow j (χ (q g)).val * z.val (q h) (q t) +
      z.val (q g) (q h*q t) at e
  rw [he] at e
  change PadicInt.toZModPow j (ε g).val * z.val (q h) (q t) - z.val (q (g*h)) (q t) +
    z.val (q g) (q (h*t)) - z.val (q g) (q h) = 0
  rw [map_mul,map_mul,sub_add_eq_add_sub,← e]
  abel

theorem outside_coboundary (M : Frame K) (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (lc : IsLocallyConstant (Function.uncurry w)) (hw : Closed (digits j ε) w)
    (v : FinPrime K) (fixed : ∀ a ∈ I (base v), ε a.val = 1)
    (unr : ∀ a ∈ I (base v), ∀ g h, w (g*a.val) h = w g h ∧ w g (h*a.val) = w g h) :
    Coboundary ((digits j ε).comp (D (base v)).subtype) (fun g h => w g.val h.val) := by
  let t := base v
  letI : CompactSpace (D t) := decomposition_compact K t.w
  letI : (I t).Normal := I_normal t
  let ψ := (digits j ε).comp (D t).subtype
  have hψ : IsLocallyConstant ψ := (NewProof.Local.cyclo_lc j).comp_continuous
    (show Continuous (D t).subtype from continuous_subtype_val)
  have hu (a) (ha : a ∈ I t) : ψ a = 1 := by
    change (Units.map (PadicInt.toZModPow j).toMonoidHom) (ε a.val) = 1
    rw [fixed a ha,map_one]
  exact procyclic_boundary (M.degree t) ψ hψ hu _
    (lc.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val))
    (fun a ha g h => unr a ha g.val h.val) (fun g h u => hw g.val h.val u.val)

variable (c : Cross K p) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (k : Type) [Field k] [Finite k] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]

include c in
theorem of_geometric (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (geo : GeoSplit k K) : Reciprocity (actualModel k₀) r := by
  intro S _ V _ a hi hs f l _ hl χ cχ hχ j z
  let M : Frame K := Classical.choice (frame_exists k₀)
  let q := (Y).proj S
  let w (g h : Γ) := z.val (q g) (q h)
  have hw : Closed (digits j ε) w := inflate_closed cχ hχ j z
  have hq : Continuous q := ((Y).quotient S).continuous
  have lc : IsLocallyConstant (Function.uncurry w) :=
    z.property.1.comp_continuous (hq.prodMap hq)
  have out (v : FinPrime K) (hv : v ∉ Set.range (fun i => (a i).v)) :
      Coboundary ((digits j ε).comp (D (base v)).subtype) (fun g h => w g.val h.val) := by
    have hvs : v ∉ S := fun h => hv ((hs v).mp h)
    have kill (b) (hb : b ∈ I (base v)) : q b.val = 1 := (Y).kill S v hvs b hb
    refine outside_coboundary M j w lc hw v ?_ ?_
    · intro b hb
      exact (DFunLike.congr_fun hχ b.val).symm.trans
        ((congrArg χ (kill b hb)).trans (map_one χ))
    intro b hb g h
    simp only [w,map_mul,kill b hb,mul_one,and_self]
  have he := scalar_reciprocity c r k k₀ full geo j w lc hw a hi f out
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (Normalize.trace (actualModel k₀) r (invariants (actualModel k₀)) (a i) (f i))
  funext g h
  rw [hl,hl]

#print axioms of_geometric
end GlobalProof.FF.Brauer
end
