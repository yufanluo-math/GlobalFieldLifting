module

public import NewProof.SelmerScalarTate

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Changing the generator of the cyclotomic twist

The same local duality theorem with a changed scalar coordinate
follows by composing the coefficient identification with a unit.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open NewProof.Moving.Number
set_option maxRecDepth 6500
set_option maxHeartbeats 340000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {T D : Action R G} {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}


lemma scale_inv (u : ℤ_[p]ˣ) (x : RationalCircle) (h : p^j • x = 0) :
    cycloRep j u • cycloRep j u⁻¹ • x = x := by
  obtain ⟨a,rfl⟩ := embed_range h
  rw [cycloRep,cycloRep,← embed_mul,← embed_mul,← mul_assoc,← map_mul,
    Units.mul_inv,map_one,one_mul]

def characterScale {X : Type} [AddCommGroup X] (u : ℤ_[p]ˣ) (h : ∀ x : X, p^j • x = 0) :
    (X →+ RationalCircle) ≃+ (X →+ RationalCircle) where
  toFun f := cycloRep j u • f
  invFun f := cycloRep j u⁻¹ • f
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    have eq := scale_inv (j := j) u⁻¹ (f x) (by rw [← map_nsmul,h,map_zero])
    rw [inv_inv] at eq
    exact eq
  right_inv f := AddMonoidHom.ext fun x => scale_inv (j := j) u (f x)
    (by rw [← map_nsmul,h,map_zero])
  map_add' f g := smul_add _ f g

def twistPair (e : FiniteDual T D ε j) (u : ℤ_[p]ˣ) : FiniteDual T D ε j where
  finiteT := e.finiteT
  finiteD := e.finiteD
  torsionT := e.torsionT
  torsionD := e.torsionD
  e := ⟨cycloRep j u • e.e.pair,by
    intro r x y
    change cycloRep j u • e.e.pair x (r • y) = cycloRep j u • e.e.pair (r • x) y
    rw [e.e.balanced]⟩
  perfect := (characterScale u e.torsionT).bijective.comp e.perfect
  twist := by
    intro g x y
    change cycloRep j u • e.e.pair (T.act g x) (D.act g y) =
      cycloRep j (ε g) • cycloRep j u • e.e.pair x y
    rw [e.twist,smul_comm]

theorem LocalTate.transport {inv inv' : (G → G → RationalCircle) → RationalCircle}
    (A : LocalTate G R ε inv) (u : ℤ_[p]ˣ)
    (h : ∀ (j : ℕ) (z : G → G → RationalCircle), (∀ g k, p^j • z g k = 0) →
      inv' z = inv (fun g k => cycloRep j u • z g k)) :
    LocalTate G R ε inv' where
  boundaries := by
    intro j f lc kill
    have he (g k : G) : p^j • (cycloRep j (ε g) • f k - f (g*k) + f g) = 0 := by
      rw [smul_add,smul_sub,smul_comm _ (cycloRep j (ε g)),kill,kill,kill,
        smul_zero,sub_zero,add_zero]
    rw [h j _ he]
    have hz : ∀ g, p^j • cycloRep j u • f g = 0 := by
      intro g
      rw [smul_comm,kill,smul_zero]
    convert A.boundaries j _ (lc.comp (fun t => cycloRep j u • t)) hz using 2
    funext g k
    dsimp only [Function.comp_apply]
    rw [smul_add,smul_sub,smul_comm]
  tate := by
    intro T D j e
    obtain ⟨t,inj,hf⟩ := A.tate T D j (twistPair e u)
    refine ⟨t,inj,fun x y => ?_⟩
    rw [hf,h j _ (cup_killed e x y)]
    rfl

#print axioms LocalTate.transport
end NewProof.Selmer.Standard
