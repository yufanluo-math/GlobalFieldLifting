module

public import NewProof.SelmerDegree
public import NewProof.SelmerSite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The two degree sums for an actual allowed set of places
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField NewProof.Local GroundTheory.Global
open scoped GroundTheory.Global.SemiLocal
set_option maxRecDepth 6500
set_option maxHeartbeats 450000
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {S₀ : Finset (Place K)}

theorem signature (plus minus : InfinitePlace K → ℕ) (req : ContainsRequired p S₀) :
    Triples.Setup.FixedSeed.Signature S₀ (kind p plus minus) := by
  classical
  let a : SemiLocal.PlacesOver K (primeBelow p) ↪ Place K :=
    ⟨fun v => .inl v.val, fun _ _ e => Subtype.ext (Sum.inl.inj e)⟩
  let b : InfinitePlace K ↪ Place K := ⟨Sum.inr,Sum.inr_injective⟩
  have ha : Finset.univ.map a ⊆ S₀ := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact req.1 w ((over_iff p w.val).mp w.property)
  have hb : Finset.univ.map b ⊆ S₀ := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact req.2 w
  constructor
  · trans Module.finrank ℚ K
    · rw [← Finset.sum_subset (f := fun v => (kind p plus minus v).degree) ha,
        Finset.sum_map, ← sum_degree p K]
      · refine Finset.sum_congr rfl fun v _ => ?_
        change (kind p plus minus (.inl v.val)).degree = _
        rw [kind_above plus minus _ ((over_iff p v.val).mp v.property)]
        rfl
      · rintro (v|w) _ hn
        · have hv : ¬ Above p v := fun h =>
            hn (Finset.mem_map.mpr ⟨⟨v,(over_iff p v).mpr h⟩,Finset.mem_univ _,rfl⟩)
          rw [kind_away plus minus v hv]
          rfl
        · simp only [kind]
          split <;> rfl
    · rw [← Finset.sum_subset (f := fun v => (kind p plus minus v).archDegree) hb,
        Finset.sum_map, ← InfinitePlace.sum_mult_eq]
      · refine Finset.sum_congr rfl fun w _ => ?_
        change w.mult = (kind p plus minus (.inr w)).archDegree
        simp only [InfinitePlace.mult,kind]
        split <;> rfl
      · rintro (v|w) _ hn
        · simp only [kind]
          split <;> rfl
        · exact (hn (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩)).elim
  · rintro (v|w) hv
    · exact kind_away plus minus v fun h => hv (req.1 v h)
    · exact (hv (req.2 w)).elim

#print axioms signature
end NewProof.Selmer.Number
