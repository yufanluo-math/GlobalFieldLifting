module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Abel

@[expose] public section


/-! Defects of a section and of local markings in an abelian coefficient
kernel. The signs are those of the manuscript's compact cone. -/

namespace LiftingAudit

variable {G E M : Type*} [Group G] [Group E] [AddCommGroup M]
  (ι : Multiplicative M →* E) (s : G → E)
  (act : G → M ≃+ M)

def insertSectionCoefficient (x : M) : E := ι (Multiplicative.ofAdd x)

private theorem insert_add (x y : M) : insertSectionCoefficient ι (x + y) = insertSectionCoefficient ι x * insertSectionCoefficient ι y := map_mul ι _ _

def sectionOneDifferential (u : G → M) (g h : G) : M :=
  act g (u h) - u (g * h) + u g

def sectionCorrect (u : G → M) (g : G) : E := insertSectionCoefficient ι (u g) * s g

omit [Group G] in
theorem sectionCorrect_projection {Q : Type*} [Group Q] (p : E →* Q)
    (hker : ∀ a, p (insertSectionCoefficient ι a) = 1) (u : G → M) (g : G) :
    p (sectionCorrect ι s u g) = p (s g) := by
  rw [sectionCorrect, map_mul, hker, one_mul]

omit [Group G] in
theorem sectionCorrect_locallyConstant [TopologicalSpace G] (u : G → M)
    (hs : IsLocallyConstant s) (hu : IsLocallyConstant u) : IsLocallyConstant (sectionCorrect ι s u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [hs.eventually_eq g, hu.eventually_eq g] with x h₁ h₂
  rw [sectionCorrect, sectionCorrect, h₁, h₂]

variable (conj : ∀ (g : G) (x : M), s g * insertSectionCoefficient ι x = insertSectionCoefficient ι (act g x) * s g)
  (c : G → G → M) (hc : ∀ g h, s g * s h = insertSectionCoefficient ι (c g h) * s (g * h))

include conj hc in
/-- A change of the section adds the inhomogeneous coboundary. -/
theorem sectionCorrect_defect (u : G → M) (g h : G) :
    sectionCorrect ι s u g * sectionCorrect ι s u h =
      insertSectionCoefficient ι (c g h + sectionOneDifferential act u g h) * sectionCorrect ι s u (g * h) := by
  calc
    _ = insertSectionCoefficient ι (u g) * ((s g * insertSectionCoefficient ι (u h)) * s h) := by simp only [sectionCorrect, mul_assoc]
    _ = insertSectionCoefficient ι (u g + act g (u h)) * (s g * s h) := by rw [conj, insert_add]; simp only [mul_assoc]
    _ = insertSectionCoefficient ι ((u g + act g (u h)) + c g h) * s (g * h) := by
      rw [hc]; simp only [insert_add, mul_assoc]
    _ = _ := by
      change _ = insertSectionCoefficient ι (c g h + sectionOneDifferential act u g h) * (insertSectionCoefficient ι (u (g * h)) * s (g * h))
      rw [← mul_assoc, ← insert_add]
      congr 2
      unfold sectionOneDifferential
      abel

include conj hc in
theorem section_defect_cocycle (inj : Function.Injective ι) (g h k : G) :
    act g (c h k) - c (g * h) k + c g (h * k) - c g h = 0 := by
  have left : (s g * s h) * s k = insertSectionCoefficient ι (c g h + c (g * h) k) * s (g * h * k) := by
    rw [hc, mul_assoc, hc]
    simp only [insert_add, mul_assoc]
  have right : s g * (s h * s k) = insertSectionCoefficient ι (act g (c h k) + c g (h * k)) * s (g * (h * k)) := by
    rw [hc, ← mul_assoc, conj, mul_assoc, hc, insert_add, mul_assoc]
  have eq := left.symm.trans ((mul_assoc _ _ _).trans right)
  rw [mul_assoc g h k] at eq
  have hEq : c g h + c (g * h) k = act g (c h k) + c g (h * k) :=
    (congrArg Multiplicative.toAdd (inj (mul_right_cancel eq)))
  rw [sub_eq_zero, sub_add_eq_add_sub, ← hEq, add_sub_cancel_right]

variable {U : Type*} [Group U] (loc : U →* G)
  (σ : U →* E) (b : U → M)
  (hb : ∀ x, σ x = insertSectionCoefficient ι (b x) * s (loc x))

include conj hc hb in
/-- The local marking is multiplicative, so its discrepancy has the
negative of the restricted global defect as coboundary. -/
theorem marked_local_differential (inj : Function.Injective ι) (x y : U) :
    sectionOneDifferential (act ∘ loc) b x y = -c (loc x) (loc y) := by
  have rhs : σ x * σ y =
      insertSectionCoefficient ι ((b x + act (loc x) (b y)) + c (loc x) (loc y)) * s (loc (x * y)) := by
    rw [hb x, hb y, map_mul loc, mul_assoc, ← mul_assoc (s (loc x)), conj, mul_assoc,
      hc, insert_add, insert_add]
    simp only [mul_assoc]
  have eq := (hb (x * y)).symm.trans ((map_mul σ x y).trans rhs)
  have hEq : b (x * y) = (b x + act (loc x) (b y)) + c (loc x) (loc y) :=
    congrArg Multiplicative.toAdd (inj (mul_right_cancel eq))
  change act (loc x) (b y) - b (x * y) + b x = _
  rw [hEq]
  abel

include hb in
/-- The local defect changes by the marking correction minus the
restricted section correction. -/
theorem marked_local_correct (u : G → M) (z : U → M) (x : U) :
    insertSectionCoefficient ι (z x) * σ x = insertSectionCoefficient ι (b x + z x - u (loc x)) * sectionCorrect ι s u (loc x) := by
  rw [hb, ← mul_assoc, ← insert_add]
  change insertSectionCoefficient ι (z x + b x) * s (loc x) = insertSectionCoefficient ι (b x + z x - u (loc x)) * (insertSectionCoefficient ι (u (loc x)) * s (loc x))
  rw [← mul_assoc, ← insert_add, sub_add_cancel, add_comm]

section MarkedLift

variable {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (locs : ∀ v, L v →* G)
  (family : ∀ v, Set (L v →* E))
  (Z : ∀ v, AddSubgroup (L v → M))
  (σs : ∀ v, L v →* E) (hσs : ∀ v, σs v ∈ family v)
  (bs : ∀ v, L v → M) (hbs : ∀ v x, σs v x = insertSectionCoefficient ι (bs v x) * s (locs v x))
  (window : ∀ v (σ₀ : L v →* E), σ₀ ∈ family v → ∀ (z : L v → M), z ∈ Z v →
    ∃ τ ∈ family v, ∀ x, τ x = insertSectionCoefficient ι (z x) * σ₀ x)
  (coboundaries : ∀ v (a : M), (fun x => act (locs v x) a - a) ∈ Z v)

include conj hc hσs hbs window coboundaries in
/-- The marked-obstruction criterion once a compact primitive and the
allowed degree-one boundary give a representative for its vanishing. -/
theorem exists_marked_lift_of_compact_primitive
    (f : G → M) (t : V → M) (k : ∀ v, L v → M) (hk : ∀ v, k v ∈ Z v)
    (hf : ∀ g h, c g h = sectionOneDifferential act f g h)
    (hloc : ∀ v x, bs v x = k v x - f (locs v x) - (act (locs v x) (t v) - t v))
    (hs₁ : s 1 = 1) (hf₁ : f 1 = 0) :
    ∃ P : G →* E, (∀ g, P g = sectionCorrect ι s (-f) g) ∧
      ∀ v, P.comp (locs v) ∈ family v := by
  let P : G →* E := {
    toFun := sectionCorrect ι s (-f)
    map_one' := by
      rw [sectionCorrect, Pi.neg_apply, hf₁, neg_zero, show insertSectionCoefficient ι (0 : M) = 1 from map_one ι, hs₁, mul_one]
    map_mul' := fun g h => by
      have hcorrect := sectionCorrect_defect ι s act conj c hc (-f) g h
      have hz : c g h + sectionOneDifferential act (-f) g h = 0 := by
        rw [hf]
        simp only [sectionOneDifferential, Pi.neg_apply, map_neg]
        abel
      rw [hz, show insertSectionCoefficient ι (0 : M) = 1 from map_one ι, one_mul] at hcorrect
      exact hcorrect.symm }
  refine ⟨P, fun _ => rfl, fun v => ?_⟩
  let z : L v → M := (fun x => act (locs v x) (t v) - t v) - k v
  have hz : z ∈ Z v := (Z v).sub_mem (coboundaries v (t v)) (hk v)
  obtain ⟨τ, hτ, hτapply⟩ := window v (σs v) (hσs v) z hz
  have hcompare : τ = P.comp (locs v) := by
    ext x
    rw [hτapply, hbs v x, ← mul_assoc, ← insert_add]
    change insertSectionCoefficient ι (z x + bs v x) * s (locs v x) = insertSectionCoefficient ι (-f (locs v x)) * s (locs v x)
    rw [hloc]
    congr 2
    dsimp [z]
    abel
  exact hcompare ▸ hτ

end MarkedLift

#print axioms sectionCorrect_defect
#print axioms sectionCorrect_projection
#print axioms sectionCorrect_locallyConstant
#print axioms section_defect_cocycle
#print axioms marked_local_differential
#print axioms marked_local_correct
#print axioms exists_marked_lift_of_compact_primitive

end LiftingAudit
