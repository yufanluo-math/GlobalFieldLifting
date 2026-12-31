module

public import GlobalProof.Curve
public import NewProof.BootstrapOld
public import NewProof.MovingNumberRegular
public import NewProof.Chebotarev

@[expose] public section


/-!
# Conjugacy, the class of arithmetic Frobenius and finite exclusions

The valuation transport follows AbsoluteInertiaConjugation433. Here it
works directly in the algebraic closure of an imperfect field. It also
transports the arithmetic Frobenius condition on the residue field.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof IsLocalRing
open scoped Pointwise
variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "L" => AlgebraicClosure K

def Transitive (K : Type) [Field K] : Prop :=
  ∀ a b : Point K, a.v = b.v → ∃ g : Gal(AlgebraicClosure K/K), g • a.w = b.w

def transport {a b : Point K} {g : Gal(AlgebraicClosure K/K)} (h : g • a.w = b.w) : a.w ≃+* b.w where
  toFun x := ⟨g x,h ▸ ValuationSubring.smul_mem_pointwise_smul g (x : L) a.w x.property⟩
  invFun y := ⟨g.symm y,ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp
    (show y.val ∈ g • a.w from h.symm ▸ y.property)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x)
  right_inv y := Subtype.ext (g.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul g (x:L) (y:L))
  map_add' x y := Subtype.ext (map_add g (x:L) (y:L))

variable {a b : Point K} {g : Gal(AlgebraicClosure K/K)}

def conj (h : g • a.w = b.w) : D a →* D b where
  toFun x := ⟨g * x.val * g⁻¹, by
    change (g * x.val * g⁻¹) • b.w = b.w
    have hx : x.val • a.w = a.w := x.property
    rw [← h, mul_smul,inv_smul_smul,mul_smul,hx]⟩
  map_one' := by
    apply Subtype.ext
    change g * 1 * g⁻¹ = 1
    simp
  map_mul' x y := by
    apply Subtype.ext
    change g * (x.val*y.val) * g⁻¹ = g * x.val * g⁻¹ * (g * y.val * g⁻¹)
    simp [mul_assoc]

theorem conj_surj (h : g • a.w = b.w) : Function.Surjective (conj h) := by
  intro y
  have hh : g⁻¹ • b.w = a.w := by rw [← h, inv_smul_smul]
  refine ⟨conj hh y, Subtype.ext ?_⟩
  change g * (g⁻¹ * y.val * (g⁻¹)⁻¹) * g⁻¹ = y.val
  simp [mul_assoc]

theorem conj_cont (h : g • a.w = b.w) : Continuous (conj h) :=
  (show Continuous (fun x : D a => g * x.val * g⁻¹) from
    (continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem conj_residue (h : g • a.w = b.w) (x : D a) (y : ResidueField a.w) :
    conj h x • ResidueField.mapEquiv (transport h) y =
      ResidueField.mapEquiv (transport h) (x • y) := by
  obtain ⟨z,rfl⟩ := residue_surjective y
  rw [← ResidueField.residue_smul]
  change conj h x • residue b.w (transport h z) = residue b.w (transport h (x • z))
  rw [← ResidueField.residue_smul]
  apply congrArg (residue b.w)
  apply Subtype.ext
  change g (x.val (g.symm (g z))) = g (x.val z)
  rw [g.symm_apply_apply]

theorem conj_inertia (h : g • a.w = b.w) (x : D a) :
    conj h x ∈ I b ↔ x ∈ I a := by
  change MulSemiringAction.toRingAut (D b) (ResidueField b.w) (conj h x) = 1 ↔
    MulSemiringAction.toRingAut (D a) (ResidueField a.w) x = 1
  let e := ResidueField.mapEquiv (transport h)
  constructor
  · intro he
    ext y
    apply e.injective
    change e (x • y) = e y
    rw [show e (x • y) = conj h x • e y from (conj_residue h x y).symm]
    exact DFunLike.congr_fun he (e y)
  · intro he
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    have hz : x • z = z := DFunLike.congr_fun he z
    exact (conj_residue h x z).trans (congrArg e hz)

theorem conj_frob (h : g • a.w = b.w) (hv : a.v = b.v) (x : D a)
    (hx : ArithmeticFrobenius a x) : ArithmeticFrobenius b (conj h x) := by
  let e := ResidueField.mapEquiv (transport h)
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  exact (conj_residue h x z).trans (by rw [hx,map_pow,hv])

theorem same_frob {x y : D a} (hx : ArithmeticFrobenius a x) (hy : ArithmeticFrobenius a y) :
    x / y ∈ I a := by
  change (MulSemiringAction.toRingAut (D a) (ResidueField a.w)) (x/y) = 1
  rw [map_div,div_eq_one]
  ext r
  exact (hx r).trans (hy r).symm

def Point.translate (a : Point K) (g : Γ) : Point K where
  v := a.v
  w := g • a.w
  liesOver := by
    rw [← a.liesOver]
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change g.symm (algebraMap K L x) ∈ a.w ↔ _
    rw [g.symm.commutes]

/-- The qualitative Chebotarev theorem. The represented element is in
the given conjugacy class. There is no prescribed degree for the prime. -/
def FrobeniusClasses (K : Type) [Field K] : Prop :=
  ∀ (E : Type) [Group E] [Finite E] (f : Gal(AlgebraicClosure K/K) →* E),
    IsLocallyConstant f → ∀ (x : Gal(AlgebraicClosure K/K)) (S : Finset (FinPrime K)),
      ∃ a : Point K, a.v ∉ S ∧ (∀ y ∈ I a, f y.val = 1) ∧
        ∃ y : D a, ArithmeticFrobenius a y ∧
        ∃ g : Gal(AlgebraicClosure K/K), f (g * y.val * g⁻¹) = f x

theorem exact_frob (C : FrobeniusClasses K)
    {E : Type} [Group E] [Finite E] (f : Γ →* E) (hc : IsLocallyConstant f)
    (x : Γ) (S : Finset (FinPrime K)) :
    ∃ a : Point K, a.v ∉ S ∧ (∀ y ∈ I a, f y.val = 1) ∧
      ∃ y : D a, ArithmeticFrobenius a y ∧ f y.val = f x := by
  obtain ⟨a,hv,hi,y,hy,g,he⟩ := C E f hc x S
  have e : g • a.w = (a.translate g).w := rfl
  refine ⟨a.translate g,hv,?_,conj e y,conj_frob e rfl _ hy,he⟩
  intro z hz
  obtain ⟨w,rfl⟩ := conj_surj e z
  change f (g * w.val * g⁻¹) = 1
  rw [map_mul,map_mul,map_inv,hi w ((conj_inertia e w).mp hz),mul_one,mul_inv_cancel]

namespace Frame
variable (M : Frame K) (T : Transitive K)

theorem chebotarev (C : FrobeniusClasses K) : NewProof.Chebotarev M.sites := by
  intro E _ _ f hc x S
  obtain ⟨a,hv,hi,y,hy,he⟩ := exact_frob C f hc x S
  refine ⟨(a,0),hv,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hi z hz
  · have hd : f ((M.φ a).val / y.val) = 1 := hi _ (same_frob (M.frobenius a) hy)
    rw [map_div,div_eq_one,he] at hd
    change f (M.shiftFrob a 0).val = _
    rw [shiftFrob,zpow_zero,mul_one,hd]

include T in
theorem changeBranch : Bootstrap.Change M.sites := by
  intro r t h
  obtain ⟨g,hg⟩ := T r.1 t.1 h
  exact ⟨g,fun x hx => (conj hg ⟨x,hx⟩).property⟩

include T in
theorem conjugate : Moving.Number.Conjugate M.sites := by
  intro r t h
  obtain ⟨g,hg⟩ := T r.1 t.1 h.symm
  refine ⟨g,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := conj_surj hg ⟨x,hx⟩
  exact ⟨y.val,y.property,congrArg Subtype.val hy.symm⟩

include T in
theorem inertia_conj (r t : Branch K) (h : M.sites.prime t = M.sites.prime r)
    (x : Γ) (hx : x ∈ M.sites.inertia t) :
    ∃ g y, y ∈ M.sites.inertia r ∧ x = g * y * g⁻¹ := by
  obtain ⟨g,hg⟩ := T r.1 t.1 h.symm
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := conj_surj hg z
  exact ⟨g,y.val,⟨y,(conj_inertia hg y).mp hz,rfl⟩,rfl⟩
end Frame
#print axioms Frame.chebotarev
#print axioms Frame.inertia_conj
end GlobalProof.FF
end
