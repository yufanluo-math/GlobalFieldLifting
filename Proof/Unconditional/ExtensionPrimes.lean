module

public import Unconditional.ExtensionBridge
public import GlobalProof.Finiteness

@[expose] public section


/-!
# Primes in a finite extension

A prime above v must be a pole of any chosen function with a pole at v.
This gives finiteness without using the ramification formula.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open IsLocalRing
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 13500
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
local notation "Ω" => AlgebraicClosure K

def Above (S : Finset (FinPrime K)) (w : FinPrime E) : Prop :=
  ∃ v ∈ S, w.val.comap (algebraMap K E) = v.val

/-- The prime above v attached to a chosen prolongation of v. -/
def prime (a : Point K) : FinPrime E :=
  ⟨a.w.comap (algebraMap E Ω),by
    intro h
    apply a.v.property
    rw [← a.liesOver,IsScalarTower.algebraMap_eq K E Ω,← ValuationSubring.comap_comap,h]
    exact top_unique (fun x _ => ValuationSubring.mem_top (algebraMap K E x))⟩

theorem prime_below (a : Point K) :
    (prime E a).val.comap (algebraMap K E) = a.v.val := by
  change (a.w.comap _).comap _ = _
  rw [ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq,a.liesOver]

theorem prime_above (S : Finset (FinPrime K)) (a : Point K) :
    Above E S (prime E a) ↔ a.v ∈ S := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (show a.v = v from Subtype.ext ((prime_below E a).symm.trans he)).symm ▸ hv
  exact fun h => ⟨a.v,h,prime_below E a⟩

def liftPoint (a : Point K) : Point E where
  v := prime E a
  w := a.w.comap (bridge E).toRingEquiv.toRingHom
  liesOver := by
    rw [ValuationSubring.comap_comap]
    have eq : (bridge E).toRingEquiv.toRingHom.comp (algebraMap E (AlgebraicClosure E)) =
        algebraMap E Ω := RingHom.ext (bridge E).commutes
    rw [eq]
    rfl

variable {E}

def Link (a : Point K) (b : Point E) : Prop :=
  ∀ y : AlgebraicClosure E, bridge E y ∈ a.w ↔ y ∈ b.w

variable (E)

theorem lift_link (a : Point K) : Link a (liftPoint E a) := fun _ => Iff.rfl

section arithmetic
variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) E] [FunctionField F E]
include F

theorem finite_above (S : Finset (FinPrime K)) : Set.Finite {w : FinPrime E | Above E S w} := by
  have pole (v : FinPrime K) : ∃ x : K, x ∉ v.val := by
    by_contra! h
    exact v.property (top_unique (fun x _ => h x))
  choose x hx using pole
  apply (S.finite_toSet.biUnion (t := fun v => {w : FinPrime E | algebraMap K E (x v) ∉ w.val})
    (fun v _ => finite_poles F _)).subset
  rintro w ⟨v,hv,h⟩
  apply Set.mem_biUnion (x := v) hv
  change algebraMap K E (x v) ∉ w.val
  rw [← ValuationSubring.mem_comap,h]
  exact hx _

theorem below_exists [Infinite K] (w : FinPrime E) :
    ∃ v : FinPrime K, w.val.comap (algebraMap K E) = v.val := by
  refine ⟨⟨w.val.comap (algebraMap K E),?_⟩,rfl⟩
  intro h
  have he (x : K) : algebraMap K E x ∈ w.val :=
    show x ∈ w.val.comap (algebraMap K E) by rw [h]; exact ValuationSubring.mem_top _
  let f : K →+* ResidueField w.val := (residue w.val).comp
    ((algebraMap K E).codRestrict w.val he)
  letI : Finite (ResidueField w.val) := finite_residue F w
  letI : Finite K := Finite.of_injective f f.injective
  exact _root_.not_finite K

theorem point_below [Infinite K] (b : Point E) : ∃ a : Point K, Link a b ∧ prime E a = b.v := by
  obtain ⟨v,hv⟩ := below_exists E F b.v
  let w := b.w.comap (bridge E).symm.toRingEquiv.toRingHom
  have he : w.comap (algebraMap E Ω) = b.v.val := by
    unfold w
    rw [ValuationSubring.comap_comap]
    have eq : (bridge E).symm.toRingEquiv.toRingHom.comp (algebraMap E Ω) =
        algebraMap E (AlgebraicClosure E) := RingHom.ext (bridge E).symm.commutes
    rw [eq,b.liesOver]
  have h : w.comap (algebraMap K Ω) = v.val := by
    rw [IsScalarTower.algebraMap_eq K E Ω,← ValuationSubring.comap_comap,he,hv]
  refine ⟨⟨v,w,h⟩,?_,Subtype.ext he⟩
  intro y
  change (bridge E).symm (bridge E y) ∈ b.w ↔ y ∈ b.w
  rw [AlgEquiv.symm_apply_apply]

end arithmetic
#print axioms finite_above
#print axioms point_below
end GlobalProof.FF.Extension
end
