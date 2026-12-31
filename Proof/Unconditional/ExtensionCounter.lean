module

public import Unconditional.ExtensionWeights

@[expose] public section


/-!
# Counting invariant characters via orbit labels

A label may describe only part of a local orbit. It suffices that two
coordinates with the same label belong to the same orbit. We do not
need a bijection between orbits and the primes of the extension.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Shapiro
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem coordinate_bound {Y X T C : Type} [Finite T] [Finite C] [Zero C]
    (read : Y → X → C) (key : X → T) (inj : Function.Injective read)
    (dep : ∀ x y, key x = key y → ∀ a b, read a x = read b x → read a y = read b y) :
    Nat.card Y ≤ Nat.card C ^ Nat.card T := by
  classical
  let choose (a : Y) (t : T) : C :=
    if h : ∃ x, key x = t then read a h.choose else 0
  have hchoose : Function.Injective choose := by
    intro a b he
    apply inj
    funext y
    have hy : ∃ x, key x = key y := ⟨y,rfl⟩
    apply dep hy.choose y hy.choose_spec a b
    have h := congrFun he (key y)
    simpa only [choose,dif_pos hy] using h
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective choose hchoose

variable {G H V T : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] {U : V → Type} [∀ i, Group (U i)] [∀ i, TopologicalSpace (U i)]
    (W : Cosets G H) {p : ℕ} [Fact p.Prime] [Finite T]
    (l : ∀ i, U i →* G) (hl : ∀ i, Continuous (l i))
    {ε : ∀ i, U i →* ℤ_[p]ˣ} {B : ∀ i, Selmer.Action ℤ (U i)}
    (e : ∀ i, FiniteDual ((W.ind (Shapiro.trivial H p)).restrict (l i) (hl i)) (B i) (ε i) 1)

include e in
theorem weight_bound (mark : V → W.X → T)
    (orbit : ∀ i j x y, mark i x = mark j y → i = j ∧ ∃ g : U i, W.shift (l i g) x = y) :
    Nat.card (∀ i, (B i).H0) ≤ p ^ Nat.card T := by
  haveI := char_finite (ZMod p)
  let read (a : ∀ i, (B i).H0) (z : V × W.X) :=
    weights (p := p) W (l z.1) (hl z.1) (e z.1) (a z.1) z.2
  have inj : Function.Injective read := by
    intro a b h
    funext i
    exact weights_ext (p := p) W _ _ (e i) (a i) (b i) fun x => congrFun h (i,x)
  have hb := coordinate_bound read (fun z => mark z.1 z.2) inj (by
    rintro ⟨i,x⟩ ⟨j,y⟩ hm a b h
    obtain ⟨rfl,g,rfl⟩ := orbit i j x y hm
    exact propagate (p := p) W _ _ (e i) (a i) (b i) x h g)
  rwa [char_card,Nat.card_zmod] at hb

#print axioms weight_bound
end GlobalProof.FF.Extension
end
