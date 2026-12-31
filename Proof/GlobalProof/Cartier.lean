module

public import GlobalProof.Inertia

@[expose] public section


/-!
# Admissibility of the Cartier dual

The action on additive homomorphisms to roots of unity is the
contragredient action twisted by the Galois action on the values.
All statements concern the original absolute Galois group.
-/
noncomputable section
namespace GlobalProof

variable {K V : Type} [Field K] [AddCommGroup V]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "μ" m:max => Additive (rootsOfUnity m (AlgebraicClosure K))

def rootMap (m : ℕ) (g : Γ) : μ m →+ μ m :=
  MonoidHom.toAdditive (restrictRootsOfUnity g m)

theorem rootMap_one (m : ℕ) (x : μ m) : rootMap m (1 : Γ) x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  rfl

theorem rootMap_mul (m : ℕ) (g h : Γ) (x : μ m) :
    rootMap m (g*h) x = rootMap m g (rootMap m h x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  rfl

variable (ρ : Gal(AlgebraicClosure K/K) →* Multiplicative (AddAut V))

def dualMap (m : ℕ) (g : Γ) : (V →+ μ m) →+ (V →+ μ m) where
  toFun f := (rootMap m g).comp (f.comp (ρ g⁻¹).toAdd.toAddMonoidHom)
  map_zero' := by apply AddMonoidHom.ext; intro x; exact map_zero (rootMap m g)
  map_add' f h := by apply AddMonoidHom.ext; intro x; exact map_add (rootMap m g) (f ((ρ g⁻¹).toAdd x)) (h ((ρ g⁻¹).toAdd x))

theorem dualMap_one (m : ℕ) (f : V →+ μ m) : dualMap ρ m 1 f = f := by
  apply AddMonoidHom.ext
  intro x
  change rootMap m (1 : Γ) (f ((ρ (1 : Γ)⁻¹).toAdd x)) = f x
  rw [inv_one,map_one,rootMap_one]
  rfl

theorem dualMap_mul (m : ℕ) (g h : Γ) (f : V →+ μ m) :
    dualMap ρ m (g*h) f = dualMap ρ m g (dualMap ρ m h f) := by
  apply AddMonoidHom.ext
  intro x
  change rootMap m (g*h) (f ((ρ (g*h)⁻¹).toAdd x)) =
    rootMap m g (rootMap m h (f ((ρ h⁻¹).toAdd ((ρ g⁻¹).toAdd x))))
  rw [mul_inv_rev,map_mul,rootMap_mul]
  rfl

def cartier (m : ℕ) : Γ →* Multiplicative (AddAut (V →+ μ m)) where
  toFun g := Multiplicative.ofAdd {
    toFun := dualMap ρ m g
    invFun := dualMap ρ m g⁻¹
    left_inv := fun f => by rw [← dualMap_mul,inv_mul_cancel,dualMap_one]
    right_inv := fun f => by rw [← dualMap_mul,mul_inv_cancel,dualMap_one]
    map_add' := map_add (dualMap ρ m g) }
  map_one' := Multiplicative.toAdd.injective (AddEquiv.ext (dualMap_one ρ m))
  map_mul' g h := Multiplicative.toAdd.injective (AddEquiv.ext (dualMap_mul ρ m g h))

theorem cartier_apply (m : ℕ) (g : Γ) (f : V →+ μ m) (x : V) :
    (cartier ρ m g).toAdd f x = rootMap m g (f ((ρ g⁻¹).toAdd x)) := rfl

variable {ρ} {p : ℕ} {S : Finset (Prime K)}

theorem Admissible.cartierDual (hs : Admissible p ρ S) (hp : p.Prime) (a : ℕ) :
    Admissible p (cartier ρ (p^a)) S := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro v hv w hw g hg
  have hne : residueChar v ≠ p := fun h => hv (hs.2.1 (show Sum.inl v ∈ required K p from h))
  have hρ : ρ g.val = 1 := hs.2.2 v hv w hw g hg
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro f
  apply AddMonoidHom.ext
  intro x
  change (cartier ρ (p^a) g.val).toAdd f x = f x
  rw [cartier_apply,map_inv,hρ,inv_one]
  change rootMap (p^a) g.val (f x) = f x
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact inertia_fixes hp hne hw g hg a _ ((mem_rootsOfUnity' _ _).mp (f x).toMul.property)

#print axioms cartier
#print axioms cartier_apply
#print axioms Admissible.cartierDual
end GlobalProof
end
