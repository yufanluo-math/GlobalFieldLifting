module

public import NewProof.MovingNumberBoundaries
public import NewProof.SelmerScalarProcyclic

@[expose] public section


/-! Every locally constant scalar two-cocycle factoring through the
unramified quotient is a coboundary, without a normalization assumption. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof NewProof.Moving.Number NewProof.Selmer.Standard
set_option maxRecDepth 7000
set_option maxHeartbeats 440000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {m : ℕ} [NeZero m]

theorem procyclic_boundary {I : Subgroup G} [I.Normal] {φ : G} (u : Local.Unramified I φ)
    (ψ : G →* (ZMod m)ˣ) (he : IsLocallyConstant ψ) (eu : ∀ a ∈ I, ψ a = 1)
    (w : G → G → ZMod m) (lc : IsLocallyConstant (Function.uncurry w))
    (hu : ∀ a ∈ I, ∀ x y, w (x*a) y = w x y ∧ w x (y*a) = w x y)
    (closed : Closed ψ w) : Coboundary ψ w := by
  let c := fun x y => w x y - (ψ x).val * w 1 1
  have h : Normalized ψ c := by
    constructor
    · intro y
      simpa only [c,map_one,Units.val_one,one_mul,sub_self,zero_add] using closed 1 1 y
    · intro x
      simpa only [c,one_mul,mul_one,sub_add_cancel,neg_sub,neg_zero]
        using congrArg Neg.neg (closed x 1 1)
    · intro x y z
      change w x y - (ψ x).val * w 1 1 + (w (x*y) z - (ψ (x*y)).val * w 1 1) =
        (ψ x).val * (w y z - (ψ y).val * w 1 1) + (w x (y*z) - (ψ x).val * w 1 1)
      rw [map_mul,Units.val_mul,mul_sub,← mul_assoc,show w x y =
        (ψ x).val * w y z - w (x*y) z + w x (y*z) from (sub_eq_zero.mp (closed x y z)).symm]
      abel
  have hc : IsLocallyConstant (Function.uncurry c) :=
    (lc.prodMk (he.comp_continuous continuous_fst)).comp (fun a => a.1 - a.2.val * w 1 1)
  have uc : ∀ a ∈ I, ∀ x y, c (x*a) y = c x y ∧ c x (y*a) = c x y := by
    intro a ha x y
    simp only [c,(hu a ha x y).1,(hu a ha x y).2,map_mul,eu a ha,mul_one,and_self]
  obtain ⟨z,hz,e⟩ := procyclic u ψ he (fun a ha => eu a ha) c hc uc h
  refine ⟨fun x => w 1 1 - z x,hz.comp (fun a => w 1 1 - a),?_⟩
  intro x y
  dsimp only
  rw [mul_sub,e]
  unfold c
  abel

#print axioms procyclic_boundary
end GlobalProof.FF.Brauer
end
