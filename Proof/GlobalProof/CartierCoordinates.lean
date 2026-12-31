module

public import GlobalProof.Cartier
public import GlobalProof.NormalizeRoots
public import GlobalProof.NormalizeSequence
public import NewProof.SelmerUnifiedDigits

@[expose] public section


/-!
# The Cartier dual in the finite duality input

The coordinates in the compact-support trace take values in ℚ/ℤ.
Here we identify the pʲ-torsion in ℚ/ℤ with the actual roots of unity
using exactly the same compatible sequence. A perfect twisted pairing
then identifies the second module with the full Cartier dual, even if
the modules are not free over the coefficient ring. This also treats j=0.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Selmer NewProof.Moving.Number NewProof.Selmer.Standard
open scoped Padic Classical
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "μ[" m "]" => Additive (rootsOfUnity m (AlgebraicClosure K))
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
variable (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)

def torsionCoordinates (m : ℕ) : AddSubgroup RationalCircle where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change m • x = 0 at hx
    change m • y = 0 at hy
    change m • (x+y) = 0
    rw [smul_add,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change m • x = 0 at hx
    change m • (-x) = 0
    rw [smul_neg,hx,neg_zero]

def coordinateRoot (j : ℕ) : torsionCoordinates (p^j) →+ μ[p^j] where
  toFun x := Additive.ofMul (rootsOfUnity.mkOfPowEq (r.read x.val)
    (rootCoordinate_killed r.val r.primitive r.step j x.property))
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change rootCoordinate p r.val 0 = 1
    have h := rootCoordinate_embed r.val r.primitive r.step j 0
    rwa [map_zero,ZMod.val_zero,pow_zero] at h
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact rootCoordinate_add r.val r.primitive r.step j x.property y.property

theorem coordinate_bijective (j : ℕ) : Function.Bijective (coordinateRoot r j) := by
  constructor
  · intro x y he
    have h : rootCoordinate p r.val x.val = rootCoordinate p r.val y.val :=
      congrArg (fun t : μ[p^j] => t.toMul.val.val) he
    obtain ⟨a,ha⟩ := embed_range (show p^j • x.val = 0 from x.property)
    obtain ⟨b,hb⟩ := embed_range (show p^j • y.val = 0 from y.property)
    rw [← ha,← hb,rootCoordinate_embed r.val r.primitive r.step,
      rootCoordinate_embed r.val r.primitive r.step] at h
    have e : a = b := ZMod.val_injective _ ((r.primitive j).pow_inj a.val_lt b.val_lt h)
    exact Subtype.ext (ha.symm.trans ((congrArg (embed (p^j)) e).trans hb))
  · intro y
    have h : y.toMul.val.val ^ (p^j) = 1 := (mem_rootsOfUnity' _ _).mp y.toMul.property
    obtain ⟨i,hi,hy⟩ := (r.primitive j).eq_pow_of_pow_eq_one h
    refine ⟨⟨embed (p^j) (i : ZMod (p^j)), Unified.embed_zero _⟩,?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change rootCoordinate p r.val (embed (p^j) (i : ZMod (p^j))) = y.toMul.val.val
    rw [rootCoordinate_embed r.val r.primitive r.step,ZMod.val_natCast,Nat.mod_eq_of_lt hi,hy]

def coordinateEquiv (j : ℕ) : torsionCoordinates (p^j) ≃+ μ[p^j] :=
  AddEquiv.ofBijective (coordinateRoot r j) (coordinate_bijective r j)

theorem coordinate_galois (c : Cross K p) (g : Γ) (j : ℕ) (x : RationalCircle)
    (hx : p^j • x = 0) :
    g (r.read x) = r.read (cycloRep j (ε g) • x) := by
  have h := rootCoordinate_scale r.val r.primitive r.step j (cycloRep j (ε g)) hx
  change g (rootCoordinate p r.val x) = rootCoordinate p r.val _
  rw [h]
  obtain ⟨a,rfl⟩ := embed_range hx
  rw [rootCoordinate_embed r.val r.primitive r.step,map_pow,action_root c r g j,pow_right_comm]
  rfl

def characterRestriction {A : Type} [AddCommGroup A] (m : ℕ) (kill : ∀ x : A, m • x = 0) :
    (A →+ RationalCircle) ≃+ (A →+ torsionCoordinates m) where
  toFun f := {
    toFun := fun x => ⟨f x,show m • f x = 0 by rw [← map_nsmul,kill,map_zero]⟩
    map_zero' := Subtype.ext (map_zero f)
    map_add' := fun x y => Subtype.ext (map_add f x y) }
  invFun f := (torsionCoordinates m).subtype.comp f
  left_inv f := AddMonoidHom.ext fun _ => rfl
  right_inv f := AddMonoidHom.ext fun _ => rfl
  map_add' f h := AddMonoidHom.ext fun _ => rfl

def valuesEquiv {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : B ≃+ C) : (A →+ B) ≃+ (A →+ C) where
  toFun f := e.toAddMonoidHom.comp f
  invFun f := e.symm.toAddMonoidHom.comp f
  left_inv f := AddMonoidHom.ext fun x => e.symm_apply_apply (f x)
  right_inv f := AddMonoidHom.ext fun x => e.apply_symm_apply (f x)
  map_add' f h := AddMonoidHom.ext fun x => map_add e (f x) (h x)

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {T D : Selmer.Action R G} {χ : G →* ℤ_[p]ˣ} {j : ℕ}

def cartierEquiv (e : FiniteDual T D χ j) :
    D.M ≃+ (T.M →+ μ[p^j]) :=
  ((AddEquiv.ofBijective e.e.pair.flip e.perfect).trans
    (characterRestriction (p^j) e.torsionT)).trans (valuesEquiv (coordinateEquiv r j))

/-- The identity used for the trace, with the left action on the
Galois module and the contragredient action on the homomorphisms. -/
theorem cartier_equivariance (c : Cross K p) (e : FiniteDual T D χ j)
    (u : G) (g : Γ) (h : χ u = ε g) (x : T.M) (y : D.M) :
    cartierEquiv r e (D.act u y) (T.act u x) =
      rootMap (p^j) g (cartierEquiv r e y x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change r.read (e.e.pair (T.act u x) (D.act u y)) = g (r.read (e.e.pair x y))
  rw [e.twist,h]
  exact (coordinate_galois r c g j _ (by rw [← map_nsmul,e.torsionD,map_zero])).symm

theorem finiteDual_cartier (c : Cross K p) (e : FiniteDual T D χ j)
    (q : Γ →* G) (hq : χ.comp q = ε) :
    ∃ i : D.M ≃+ (T.M →+ μ[p^j]), ∀ g : Γ, ∀ x : T.M, ∀ y : D.M,
      i (D.act (q g) y) x = rootMap (p^j) g (i y (T.act (q g)⁻¹ x)) := by
  obtain ⟨r⟩ := rootSequence c
  refine ⟨cartierEquiv r e,?_⟩
  intro g x y
  have h := cartier_equivariance r c e (q g) g (DFunLike.congr_fun hq g)
    (T.act (q g)⁻¹ x) y
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
  exact h

#print axioms coordinate_bijective
#print axioms coordinate_galois
#print axioms cartier_equivariance
#print axioms finiteDual_cartier
end GlobalProof.FF.Normalize
end
