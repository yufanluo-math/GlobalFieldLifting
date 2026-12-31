module

public import NewProof.TowerUniform
public import NewProof.SelmerPadicDegree
public import NFPlaceCompletion

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A common residue extension and a common first cyclotomic level
for every finite prime in the initial support. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Tower NewProof.Framed NewProof.Local IsLocalRing
open NumberField GroundTheory.ProfCoh NewProof.Selmer.Number
open scoped Padic Classical
set_option maxRecDepth 5800
set_option maxHeartbeats 3800000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p s d h : ℕ} [Fact p.Prime] {ι k : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field k] [Finite k] [CharP k p]
    {S : Finset (FinPlace K)} {ρ : Gal(Ω/K) →* GL ι k}
local notation "Ext" => IntermediateField k (AlgebraicClosure k)

theorem large_field (k : Type) [Field k] [Finite k] (n : ℕ) :
    ∃ L : IntermediateField k (AlgebraicClosure k), Finite L ∧ n < Nat.card L := by
  let a := Infinite.natEmbedding (AlgebraicClosure k)
  let b (x : Fin (n+1)) := a x.val
  let S := Set.range b
  let L := IntermediateField.adjoin k S
  let : Module.Finite k L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : Finite L := Finite.of_injective (Module.finBasis k L).equivFun
    (Module.finBasis k L).equivFun.injective
  let f (x : Fin (n+1)) : L := ⟨b x,IntermediateField.subset_adjoin k S ⟨x,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ e => Fin.ext (a.injective (congrArg Subtype.val e))
  exact ⟨L,inferInstance,by simpa using Nat.card_le_card_of_injective f hi⟩

def padicRank (ι : Type) [Fintype ι] (v : FinPlace K) :=
  (Fintype.card ι ^ 2 - 1) * (localDegree v + 1)

theorem padic_prime (spl : FiniteSplitting) (mat : Matsumura212) (bip : BIP)
    (v : FinPlace K) (hv : Above p v) (i : FinEmbedding Ω v)
    (hc : IsLocallyConstant ρ) :
    ∃ l : Ext, Finite l ∧ ∀ L : Ext, ∀ [Finite L], l ≤ L →
      ∃ s₀, ∀ s ≥ s₀, Eligible p ρ (atFin i) (padicRank ι v) L (algebraMap k L) s := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  obtain ⟨alg,fin,_⟩ := LiftingAudit.NFPlace.number_field_completion v p hv
  have hd := localDegree_padic p v hv
  unfold padicRank
  rw [hd]
  exact one_prime (F:=v.adicCompletion K) spl mat bip ρ (atFin i)
    (hc.comp_continuous (continuous_decompHom i))

def Away (K : Type) [Field K] [NumberField K] (p : ℕ) :=
  ∀ v : FinPlace K, ¬ Above p v → ∃ P : Subgroup (FinGroup v), P.Normal ∧ TameData P p

theorem common_level (spl : FiniteSplitting) (mat : Matsumura212) (bip : BIP)
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (hc : IsLocallyConstant ρ)
    (tame : Away K p) (S : Finset (FinPlace K)) :
    ∃ L : Ext, ∃ _ : Finite L, Fintype.card ι ^ 2 < Nat.card L ∧ SuitableField p S j ρ L ∧
      ∃ s, 2 ≤ s ∧ Fintype.card ι < p^s*(p-1) ∧
        ∀ v : S, Above p v.val →
          Eligible p ρ (atFin (j v.val)) (padicRank ι v.val) L (algebraMap k L) s := by
  let J := {v : S // Above p v.val}
  choose F hf using fun v : J => padic_prime spl mat bip v.val.val v.property (j v.val) hc
  obtain ⟨B,bf,hb⟩ := large_field k (Fintype.card ι ^ 2)
  let C : Option J → Ext
    | none => B
    | some v => F v
  let : ∀ x, Finite (C x) := fun x => match x with
    | none => bf
    | some v => (hf v).1
  obtain ⟨l,le,lf,_,_⟩ :=
    LiftingCharZero.CHT.oneFiniteOriginalIntermediateFieldContainsAllLocalCoefficientFields433 C
  obtain ⟨L,hL,ll,hS⟩ := choose_suitable_field (S:=S) j (fun v => tame v.val) hc l
  let i : B →ₐ[k] L := IntermediateField.inclusion ((le none).trans ll)
  have big := hb.trans_le (Nat.card_le_card_of_injective i i.injective)
  choose s₀ hs using fun v : J => (hf v).2 L ((le (some v)).trans ll)
  obtain ⟨r,hr⟩ := Finite.exists_le s₀
  obtain ⟨e,_,he,hn⟩ := choose_depth p 0 (Fintype.card ι)
  let s := max r e
  have le' : e ≤ s := le_max_right _ _
  have pe := Nat.pow_le_pow_right (Fact.out : p.Prime).pos le'
  refine ⟨L,hL,big,hS,s,he.trans le',hn.trans_le (Nat.mul_le_mul_right _ pe),?_⟩
  intro v hv
  exact hs ⟨v,hv⟩ s ((hr _).trans (le_max_left _ _))

#print axioms common_level
end NewProof.Number
end
