module

public import NewProof.SelmerEulerCharacter

@[expose] public section


/-! Products of perfect pairings over a finite set. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 630000
set_option maxRecDepth 6400

variable {V : Type} [Fintype V] {X Y : V → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Y i)] (t : ∀ i, X i →+ Y i →+ RationalCircle)

def productPair : (∀ i, X i) →+ (∀ i, Y i) →+ RationalCircle :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ i, t i (x i) (y i))
    (fun y z => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])) (by
      intro u v
      apply AddMonoidHom.ext
      intro y
      change (∑ i, t i ((u + v) i) (y i)) =
        (∑ i, t i (u i) (y i)) + ∑ i, t i (v i) (y i)
      simp only [Pi.add_apply, map_add, AddMonoidHom.add_apply, Finset.sum_add_distrib])

theorem productPair_apply (x : ∀ i, X i) (y : ∀ i, Y i) :
    productPair t x y = ∑ i, t i (x i) (y i) := rfl

private theorem perfect_half (ht : ∀ i, Function.Bijective (t i)) :
    Function.Bijective (productPair t) := by
  constructor
  · have he (i : V) (x : ∀ i, X i) (y : Y i) : productPair t x (Pi.single i y) = t i (x i) y := by
      rw [productPair_apply,Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj,map_zero]
      · simp
    intro u v huv
    funext i
    apply (ht i).1
    apply AddMonoidHom.ext
    intro y
    rw [← he,← he,huv]
  · intro g
    let h (i : V) : Y i →+ RationalCircle := AddMonoidHom.mk' (fun y => g (Pi.single i y))
      (fun _ _ => by rw [Pi.single_add,map_add])
    choose x hx using fun i => (ht i).2 (h i)
    refine ⟨x,AddMonoidHom.ext fun y => ?_⟩
    rw [productPair_apply]
    simp only [hx]
    change (∑ i, g (Pi.single i (y i))) = g y
    rw [← map_sum,Finset.univ_sum_single]

theorem product_perfect (ht : ∀ i, Function.Bijective (t i))
    (hs : ∀ i, Function.Bijective (t i).flip) :
    Function.Bijective (productPair t) ∧ Function.Bijective (productPair t).flip :=
  ⟨perfect_half t ht,perfect_half (fun i => (t i).flip) hs⟩

#print axioms product_perfect
end GlobalProof.FF.Brauer
end
