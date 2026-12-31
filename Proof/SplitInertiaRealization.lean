module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Tactic.Group

@[expose] public section


noncomputable section

open scoped Topology

namespace LiftingAudit.SplitInertiaRealization

variable {G C H : Type*} [Group G] [Group C] [Group H]
variable (u : G →* C)

/-- Conjugation in the full group induces conjugation on its inertia kernel. -/
def conjInertia (g : G) (z : u.ker) : u.ker :=
  ⟨g * z.val * g⁻¹, by
    change u (g * z.val * g⁻¹) = 1
    simp [map_mul, map_inv, MonoidHom.mem_ker.mp z.property]⟩

@[simp]
theorem conjInertia_val (g : G) (z : u.ker) :
    (conjInertia u g z).val = g * z.val * g⁻¹ := rfl

@[simp]
theorem conjInertia_one (z : u.ker) : conjInertia u 1 z = z := by
  apply Subtype.ext
  simp

theorem conjInertia_mul (g h : G) (z : u.ker) :
    conjInertia u (g*h) z = conjInertia u g (conjInertia u h z) := by
  apply Subtype.ext
  simp only [conjInertia_val]
  group

section Topological

variable [TopologicalSpace G] [TopologicalSpace C] [TopologicalSpace H]
variable [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- Equivariance at one dense arithmetic generator implies equivariance
    at every element of the unramified section. -/
theorem equivariant_of_dense_generator [T2Space H]
    (s : C →* G) (hs : Continuous s) (a : C) (ha : Dense (Subgroup.zpowers a : Set C))
    (f : u.ker →* H) (hf : Continuous f) (P : C →* H) (hP : Continuous P)
    (hmark : ∀ z, f (conjInertia u (s a) z) = P a * f z * (P a)⁻¹) :
    ∀ c z, f (conjInertia u (s c) z) = P c * f z * (P c)⁻¹ := by
  let M : Subgroup C :=
    { carrier := {c | ∀ z, f (conjInertia u (s c) z) = P c * f z * (P c)⁻¹}
      one_mem' := by intro z; simp
      mul_mem' := by
        intro c d hc hd z
        rw [map_mul, conjInertia_mul, hc, hd, map_mul]
        group
      inv_mem' := by
        intro c hc z
        have h := hc (conjInertia u (s c⁻¹) z)
        rw [← conjInertia_mul, ← map_mul, mul_inv_cancel, map_one, conjInertia_one] at h
        change f (conjInertia u (s c⁻¹) z) = P c⁻¹ * f z * (P c⁻¹)⁻¹
        rw [h, map_inv, map_inv, inv_inv]
        group }
  have hM : IsClosed (M : Set C) := by
    change IsClosed {c | ∀ z, _}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_eq _ ((hP.mul continuous_const).mul hP.inv)
    apply hf.comp
    exact ((hs.mul continuous_const).mul hs.inv).subtype_mk _
  have hai : a ∈ M := hmark
  have hclosure := closure_minimal (Subgroup.zpowers_le.mpr hai : Subgroup.zpowers a ≤ M) hM
  exact fun c => hclosure (ha c)

end Topological

/-- Canonical inertia factor after removing the unramified section. -/
def inertiaFactor (s : C →* G) (hsec : ∀ c, u (s c) = c) (g : G) : u.ker :=
  ⟨g * (s (u g))⁻¹, by change u (g * (s (u g))⁻¹) = 1; simp [map_mul, map_inv, hsec]⟩

@[simp]
theorem inertiaFactor_val (s : C →* G) (hsec) (g : G) :
    (inertiaFactor u s hsec g).val = g * (s (u g))⁻¹ := rfl

@[simp]
theorem inertiaFactor_section (s : C →* G) (hsec) (c : C) :
    inertiaFactor u s hsec (s c) = 1 := by
  apply Subtype.ext
  simp [hsec]

@[simp]
theorem inertiaFactor_inertia (s : C →* G) (hsec) (z : u.ker) :
    inertiaFactor u s hsec z.val = z := by
  apply Subtype.ext
  simp [MonoidHom.mem_ker.mp z.property]

theorem inertiaFactor_mul (s : C →* G) (hsec) (g h : G) :
    inertiaFactor u s hsec (g*h) =
      inertiaFactor u s hsec g * conjInertia u (s (u g)) (inertiaFactor u s hsec h) := by
  apply Subtype.ext
  simp only [inertiaFactor_val, Subgroup.coe_mul, conjInertia_val, map_mul]
  group

/-- Assemble the inertia and unramified maps on the original group. -/
def realize (s : C →* G) (hsec : ∀ c, u (s c) = c) (f : u.ker →* H) (P : C →* H)
    (h : ∀ c z, f (conjInertia u (s c) z) = P c * f z * (P c)⁻¹) : G →* H where
  toFun g := f (inertiaFactor u s hsec g) * P (u g)
  map_one' := by simp [inertiaFactor, show (⟨(1 : G), by simp⟩ : u.ker) = 1 by rfl]
  map_mul' g g' := by
    rw [inertiaFactor_mul, map_mul, h, map_mul u, map_mul P]
    group


@[simp]
theorem realize_section (s : C →* G) (hsec) (f : u.ker →* H) (P : C →* H) (h) (c : C) :
    realize u s hsec f P h (s c) = P c := by
  change f (inertiaFactor u s hsec (s c)) * P (u (s c)) = P c
  rw [inertiaFactor_section, map_one, one_mul, hsec]

@[simp]
theorem realize_inertia (s : C →* G) (hsec) (f : u.ker →* H) (P : C →* H) (h) (z : u.ker) :
    realize u s hsec f P h z.val = f z := by
  change f (inertiaFactor u s hsec z.val) * P (u z.val) = f z
  rw [inertiaFactor_inertia, MonoidHom.mem_ker.mp z.property, map_one, mul_one]

theorem continuous_realize
    [TopologicalSpace G] [TopologicalSpace C] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] (hu : Continuous u) (s : C →* G) (hs : Continuous s)
    (hsec) (f : u.ker →* H) (hf : Continuous f) (P : C →* H) (hP : Continuous P) (h) :
    Continuous (realize u s hsec f P h) :=
  (hf.comp ((continuous_id.mul (hs.comp hu).inv).subtype_mk _)).mul (hP.comp hu)


#print axioms equivariant_of_dense_generator
#print axioms continuous_realize
#print axioms realize_section
#print axioms realize_inertia

end LiftingAudit.SplitInertiaRealization
