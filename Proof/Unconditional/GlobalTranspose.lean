module

public import Unconditional.GlobalDual

@[expose] public section


/-! Exactness and transposition for finite Cartier duals. -/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} {A B C D E F : Selmer.Action ℤ G}
  (a : FiniteDual A D ε j) (b : FiniteDual B E ε j) (c : FiniteDual C F ε j)
  (i : A.Hom B) (r : B.Hom C)

def adj (x : E.M) : D.M :=
  (AddEquiv.ofBijective a.e.pair.flip a.perfect).symm
    ((b.e.pair.flip x).comp i.map.toAddMonoidHom)

theorem adj_ev (x : A.M) (y : E.M) : a.e.pair x (adj a b i y) = b.e.pair (i.map x) y :=
  DFunLike.congr_fun ((AddEquiv.ofBijective a.e.pair.flip a.perfect).apply_symm_apply
    ((b.e.pair.flip y).comp i.map.toAddMonoidHom)) x

def intLinear (f : E.M →+ D.M) : E.M →ₗ[ℤ] D.M where
  __ := f
  map_smul' s x := by
    have h : (Int.cast s : ℤ) = s := Int.cast_id
    rw [RingHom.id_apply,← h,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact map_zsmul f s x

def tr (a : FiniteDual A D ε j) (b : FiniteDual B E ε j) (i : A.Hom B) : E.Hom D where
  map := intLinear (AddMonoidHom.mk' (adj a b i) fun y z => a.perfect.1 (AddMonoidHom.ext fun x => by
    change a.e.pair x (adj a b i (y+z)) = a.e.pair x (adj a b i y + adj a b i z)
    rw [map_add,adj_ev,adj_ev,adj_ev,map_add]))
  equiv g y := by
    apply a.perfect.1
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := (A.act g).surjective x
    change a.e.pair (A.act g x) (adj a b i (E.act g y)) =
      a.e.pair (A.act g x) (D.act g (adj a b i y))
    rw [adj_ev,i.equiv,b.twist,a.twist,adj_ev]

theorem tr_ev (x : A.M) (y : E.M) :
    a.e.pair x ((tr a b i).map y) = b.e.pair (i.map x) y := adj_ev a b i x y

theorem tr_exact (ex : Action.Exact i r) :
    Action.Exact (tr b c r) (tr a b i) := by
  haveI := a.finiteT
  constructor
  · intro x y h
    apply c.perfect.1
    apply AddMonoidHom.ext
    intro z
    obtain ⟨z,rfl⟩ := ex.onto z
    change c.e.pair (r.map z) x = c.e.pair (r.map z) y
    rw [← tr_ev b c r,← tr_ev b c r,h]
  · intro y
    obtain ⟨f,hf⟩ := extend_char i.map.toAddMonoidHom ex.inj (a.e.pair.flip y)
    obtain ⟨z,rfl⟩ := b.perfect.2 f
    refine ⟨z,a.perfect.1 ?_⟩
    apply AddMonoidHom.ext
    intro x
    exact (tr_ev a b i x z).trans (DFunLike.congr_fun hf x)
  · intro x
    constructor
    · intro hx
      obtain ⟨f,hf⟩ := through_quotient r.map.toAddMonoidHom ex.onto (b.e.pair.flip x) (by
        intro y hy
        obtain ⟨z,rfl⟩ := (ex.exact y).mp hy
        change b.e.pair (i.map z) x = 0
        rw [← tr_ev a b i,hx,map_zero])
      obtain ⟨y,rfl⟩ := c.perfect.2 f
      refine ⟨y,b.perfect.1 ?_⟩
      apply AddMonoidHom.ext
      intro z
      exact (tr_ev b c r z y).trans (hf z)
    · rintro ⟨y,rfl⟩
      apply a.perfect.1
      apply AddMonoidHom.ext
      intro z
      change a.e.pair z ((tr a b i).map ((tr b c r).map y)) = a.e.pair z 0
      rw [tr_ev,tr_ev,ex.zero,map_zero,map_zero]
      rfl

#print axioms tr_exact
end GlobalProof.FF.GlobalLong
end
