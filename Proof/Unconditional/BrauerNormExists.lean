module

public import Unconditional.BrauerPicExact

@[expose] public section


/-! Hasse's norm principle for a cyclic constant extension, evaluated
on scalars with vanishing local invariants. -/
noncomputable section
namespace GlobalProof.FF.Brauer.ConstantExtension
open GroundTheory.FunctionField NewProof.Moving.Number
set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 115000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [IsFunctionField k E]
  [FiniteDimensional K E] [IsGalois K E] [Infinite K]
  {m : ℕ} [NeZero m] (M : ConstantExtension k K m E)
  (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
  (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
local notation "G" => Gal(E/K)
include M

omit [IsScalarTower k K E] [IsFunctionField k E] [IsGalois K E] [Infinite K] in
theorem norm_period (y : E) : (∏ i ∈ Finset.range m, (M.frob ^ i) y) = ∏ g : G, g y := by
  refine Finset.prod_bij (fun i _ => M.frob ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro i hi j hj he
    have h := congrArg (fun g : G => (M.coord g).toAdd.val) he
    simp only [M.pow_frob,ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at h
    exact h
  · intro g _
    refine ⟨(M.coord g).toAdd.val,Finset.mem_range.mpr (ZMod.val_lt _),
      M.coord.injective (Multiplicative.toAdd.injective ?_)⟩
    rw [pow_frob,ZMod.natCast_zmod_val]

include k₀ full in
theorem norm_exists (x : Kˣ) (h : ∀ v : FinPrime K,
      embed m (((intrinsicPrime k v).ord x.val : ZMod m) * (intrinsicPrime k v).deg) = 0) :
    ∃ y : E, y ≠ 0 ∧ (∏ i ∈ Finset.range m, (M.frob ^ i) y) = algebraMap K E x.val := by
  obtain ⟨A,hA⟩ := M.divisor_preimage k₀ full x.val h
  have hx := (map_ne_zero (algebraMap K E)).mpr x.ne_zero
  have hz : normPic K (cl A) = 0 := by rw [normPic_apply,hA,cl_divisor hx]
  obtain ⟨B,hB⟩ := M.pic_exact k₀ full (cl A) hz
  obtain ⟨T,rfl⟩ := cl_surjective B
  have hp : cl (A - (move M.frob T - T)) = 0 := by
    rw [map_sub,map_sub,← movePic_apply,hB,sub_self]
  obtain ⟨u,hu,he⟩ := (cl_zero _).mp hp
  have hd : normDiv K (divisor u : Divisor k E) = divisor (algebraMap K E x.val) := by
    rw [he,map_sub,map_sub,normDiv_move,sub_self,sub_zero,hA]
  obtain ⟨y,hy,_,hn⟩ := M.adjust full _ hx (fun g => g.commutes _) _ hu hd
  exact ⟨y,hy,(M.norm_period y).trans hn⟩

#print axioms norm_exists
end GlobalProof.FF.Brauer.ConstantExtension
end
