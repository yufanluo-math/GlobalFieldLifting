module

public import NewProof.SelmerScalarProcyclic
public import NewProof.SelmerScalarCup
public import NewProof.SelmerCup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Vanishing of unramified cups even for ramified coefficient modules

A cocycle zero on inertia takes values fixed by inertia. Its cup
with another such cocycle therefore descends in both arguments.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open NewProof.Moving.Number
set_option maxRecDepth 6500
set_option maxHeartbeats 290000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {T D : Action R G} {p m j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}


def KillsBoundaries (ε : G →* ℤ_[p]ˣ)
    (inv : (G → G → RationalCircle) → RationalCircle) : Prop :=
  ∀ (j : ℕ) (f : G → RationalCircle), IsLocallyConstant f → (∀ x, p^j • f x = 0) →
    inv (fun x y => cycloRep j (ε x) • f y - f (x*y) + f x) = 0

variable {I : Subgroup G} [I.Normal]

theorem fixes_inertia (a : T.cycles) (ha : ∀ g ∈ I, a.val g = 0)
    (x : G) (hx : x ∈ I) (y : G) : T.act x (a.val y) = a.val y := by
  have h := a.property.2 y (y⁻¹*x*y)
  have mem : y⁻¹*x*y ∈ I := by simpa using (inferInstance : I.Normal).conj_mem x hx y⁻¹
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,a.property.2,ha x hx,ha _ mem,
    map_zero,zero_add,add_zero] at h
  exact h

theorem cup_unram (e : FiniteDual T D ε j) (x : T.cycles) (y : D.cycles)
    (hx : ∀ g ∈ I, x.val g = 0) (hy : ∀ g ∈ I, y.val g = 0)
    (a : G) (ha : a ∈ I) (g h : G) :
    cup e x y (g*a) h = cup e x y g h ∧ cup e x y g (h*a) = cup e x y g h := by
  unfold cup
  rw [x.property.2,y.property.2,hx a ha,hy a ha,map_zero,map_zero,add_zero,add_zero,
    map_mul,LinearEquiv.mul_apply,fixes_inertia y hy a ha]
  exact ⟨rfl,rfl⟩

theorem cup_normalized (e : FiniteDual T D ε j) (x : T.cycles) (y : D.cycles)
    {c : G → G → ZMod (p^j)} (hc : ∀ g h, embed (p^j) (c g h) = cup e x y g h) :
    Normalized (digits j ε) c := by
  constructor
  · intro g
    apply embed_inj
    rw [hc,map_zero,cup,Inflation.cycle_one,map_zero,AddMonoidHom.zero_apply]
  · intro g
    apply embed_inj
    rw [hc,map_zero,cup,Inflation.cycle_one,map_zero,map_zero]
  · intro g h k
    apply embed_inj
    rw [map_add,map_add,embed_mul,hc,hc,hc,hc]
    exact cup_closed e x y g h k

variable [IsTopologicalGroup G] [CompactSpace G]

theorem vanish_cup {φ : G} (u : Local.Unramified I φ)
    (e : FiniteDual T D ε j) (hc : IsLocallyConstant (digits j ε)) (hu : I ≤ ε.ker)
    {inv : (G → G → RationalCircle) → RationalCircle} (bd : KillsBoundaries ε inv)
    (P : Pairing R T.H1 D.H1 RationalCircle)
    (formula : CupFormula (T := T) (D := D) (fun a b => e.e.pair a b) inv P) :
    UnramifiedCup (T := T) (D := D) I P := by
  intro x y hx hy
  obtain ⟨c,lc,read⟩ := cup_mod e x y
  have eu : I ≤ (digits j ε).ker := by
    intro g hg
    rw [MonoidHom.mem_ker,digits,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hu hg),map_one]
  have h : ∀ a ∈ I, ∀ g h, c (g*a) h = c g h ∧ c g (h*a) = c g h := by
    intro a ha g h
    have e' := cup_unram e x y hx hy a ha g h
    constructor <;> apply embed_inj (p^j) <;> rw [read,read] <;> first | exact e'.1 | exact e'.2
  obtain ⟨z,hz,eq⟩ := procyclic u _ hc eu c lc h (cup_normalized e x y read)
  let f := fun g => -embed (p^j) (z g)
  have zf (g : G) : p^j • f g = 0 := by
    rw [show f g = -embed (p^j) (z g) from rfl,smul_neg,← map_nsmul,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,map_zero,neg_zero]
  rw [formula]
  convert bd j f (hz.comp (fun a => -embed (p^j) a)) zf using 2
  funext g h
  change cup e x y g h = _ • -embed (p^j) (z h) - -embed (p^j) (z (g*h)) + -embed (p^j) (z g)
  rw [← read,eq,map_add,map_add,embed_mul,smul_neg]
  change embed (p^j) (c g h) =
    -(cycloRep j (ε g) • embed (p^j) (z h)) -
    -(embed (p^j) (z g) + cycloRep j (ε g) • embed (p^j) (z h) + embed (p^j) (c g h)) +
    -embed (p^j) (z g)
  abel

#print axioms vanish_cup
end NewProof.Selmer.Standard
