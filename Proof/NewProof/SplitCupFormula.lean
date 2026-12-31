module

public import NewProof.SplitCupBasis

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The displayed split-prime cup formula of §5. For higher powers of p
we require only one unramified entry. The sole dyadic extra datum is
a tame character modulo four at the split prime. -/
noncomputable section
namespace NewProof.SplitCup
open NewProof.Moving

variable {G P B H M : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {p m : ℕ} {inv : (X.decomp r → X.decomp r → ZMod m) →ₗ[ZMod m] ZMod m}
  {c : Coordinates X r m} [AddCommGroup M] [Module (ZMod m) M]
local notation "A" => ZMod m
local notation "D" => X.decomp r


structure Facts (X : Sites G P B) (r : B) (p m : ℕ) [NeZero m]
    (inv : (X.decomp r → X.decomp r → ZMod m) →ₗ[ZMod m] ZMod m) where
  coord : Coordinates X r m
  gen : Generated X r m
  bd : Boundaries X r m inv
  kum : ∃ (H : Type) (_ : CommGroup H), Nonempty
    (Diagonal.Kummer H (atInertia X r) (1 : X.decomp r →* (ZMod m)ˣ) coord.un.val inv)
  dyadic : m = p → p = 2 → Nonempty (Coordinates X r 4)

variable [NeZero m] (h : Facts X r p m inv)

theorem Facts.unramified (f : LocalHom X r A) :
    inv (fun x y => h.coord.un.val x * f.val y) = f.val (atInertia X r) := by
  obtain ⟨H,i,⟨kh⟩⟩ := h.kum
  exact unram_row kh f

theorem Facts.ramified [Fact p.Prime] (f : LocalHom X r A)
    (ok : m = p ∨ f.val (atInertia X r) = 0) :
    inv (fun x y => h.coord.ra.val x * f.val y) = -f.val (atFrob X r) := by
  let c := h.coord
  rw [flip h.bd c.ra f]
  have eq : (fun x y => f.val x * c.ra.val y) =
      f.val (atFrob X r) • (fun x y => c.un.val x * c.ra.val y) +
      f.val (atInertia X r) • (fun x y => c.ra.val x * c.ra.val y) := by
    funext x y
    rw [expand h.gen c f x]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have zero : f.val (atInertia X r) * inv (fun x y => c.ra.val x * c.ra.val y) = 0 := by
    rcases ok with e|e
    · subst m
      rw [prime_square h.gen c (h.dyadic rfl) h.bd,mul_zero]
    · rw [e,zero_mul]
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,zero,add_zero,
    h.unramified c.ra,c.ra_τ,mul_one]

def evaluate (b : LocalHom X r (M →ₗ[A] A)) (v : M) : LocalHom X r A where
  val x := b.val x v
  lc := b.lc.comp (fun f => f v)
  add x y := by rw [b.add,LinearMap.add_apply]

include h in
theorem mixed [Fact p.Prime] [Finite M] (a : LocalHom X r M)
    (b : LocalHom X r (M →ₗ[A] A))
    (ok : m = p ∨ a.val (atInertia X r) = 0 ∨ b.val (atInertia X r) = 0) :
    inv (fun x y => b.val y (a.val x)) = b.val (atInertia X r) (a.val (atFrob X r)) -
      b.val (atFrob X r) (a.val (atInertia X r)) := by
  let f := evaluate b (a.val (atFrob X r))
  let g := evaluate b (a.val (atInertia X r))
  have good : m = p ∨ g.val (atInertia X r) = 0 := by
    rcases ok with e|e|e
    · exact .inl e
    · exact .inr (by simp [g,evaluate,e])
    · exact .inr (by simp [g,evaluate,e])
  have he : (fun x y => b.val y (a.val x)) =
      (fun x y => h.coord.un.val x * f.val y) + (fun x y => h.coord.ra.val x * g.val y) := by
    funext x y
    rw [expand h.gen h.coord a x,map_add,map_smul,map_smul]
    rfl
  rw [he,map_add,h.unramified f,h.ramified g good,sub_eq_add_neg]
  rfl

#print axioms Facts.ramified
#print axioms mixed
end NewProof.SplitCup
end
