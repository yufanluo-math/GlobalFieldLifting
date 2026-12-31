module

public import NewProof.DiagonalCompatibility
public import NewProof.DiagonalTorus
public import DeepSpecialLinearRootWords

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Propagation from deep roots to the entire group

The kernel on root elements contains the special linear group at twice
the depth, by integral elimination. Normality and the fixed-class calculation
then give the assertion on the entire ambient subgroup.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix IsLocalRing
open LiftingAudit.RootCongruenceGroups LiftingAudit.DeepSpecialLinearRootWords

variable {n G R F : Type*} [DecidableEq n] [Fintype n] [Group G] [CommRing R] [Field F]
  {σ : G →* GL n F} {r : R →+* F} {t d : R} {H : Subgroup (GL n R)}

theorem Crossed.zero_inv {f : G → Matrix n n F} (hf : Crossed σ f)
    {g : G} (hg : Congr (f g) 0) : Congr (f g⁻¹) 0 := by
  have he := hf g⁻¹ g
  rw [inv_mul_cancel] at he
  have ha := ((Congr.refl (f g⁻¹)).add (hg.ad_apply (σ g⁻¹))).symm.trans (he.symm.trans hf.one)
  simpa only [ad_zero, add_zero] using ha

theorem two_adjustments {f : G → Matrix n n F} {A B : Matrix n n F} {g : G}
    (h : Congr (adjust σ (adjust σ f A) B g) 0) : Congr (f g) (boundary σ (A+B) g) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  simp only [adjust, boundary, zero_add] at hq
  rw [boundary, ad_add, ← hq]
  abel

variable {f : H → Matrix n n F}

def kernelImage (hf : Crossed (inclusion H r) f) : Subgroup (GL n R) where
  carrier := {A | ∃ g : H, g.val = A ∧ Congr (f g) 0}
  one_mem' := ⟨1, rfl, hf.one⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a*b, rfl, hf.zero_mul ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨a⁻¹, rfl, hf.zero_inv ha⟩

variable [IsLocalRing R]

theorem deep_in_kernel (ht : t ∈ maximalIdeal R) (hH : principalSL t ≤ H)
    (hf : Crossed (inclusion H r) f)
    (hroot : ∀ i j, i ≠ j → ∀ x, Congr (f (root hH i j (d*x))) 0) :
    principalSL ((t*d)^2) ≤ kernelImage hf := by
  have hle : rootGroup (n := n) (Ideal.span {t*d}) ≤
      (kernelImage hf).comap SpecialLinearGroup.toGL := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, x, hx, rfl⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    rw [hy, mul_assoc]
    exact ⟨_, by rw [root, dif_pos hij], hroot i j hij y⟩
  intro A hA
  have hdet : A.val.det = 1 := congrArg Units.val (Graded.mem_gamma.mp hA).2
  let B : SpecialLinearGroup n R := ⟨A.val, hdet⟩
  have he : SpecialLinearGroup.toGL B = A := Units.ext rfl
  have hb : B ∈ principalCongruence (Ideal.span {(t*d)^2}) := (special_mem B).mp (he ▸ hA)
  have hG := principalCongruence_le_rootGroup (n := n) (t*d)
    ((maximalIdeal R).mul_mem_right d ht) 1 (by decide)
  rw [pow_one] at hG
  have hm : SpecialLinearGroup.toGL B ∈ kernelImage hf := hle (hG hb)
  exact he ▸ hm

omit [IsLocalRing R] in
theorem fixed_on_normal {K : Subgroup (GL n R)} (hK : K.Normal)
    (hf : Crossed (inclusion H r) f) (hle : K ≤ H) (hker : K ≤ kernelImage hf)
    (g : H) (y : K) : Congr (ad (inclusion K r y) (f g)) (f g) := by
  have hzero (a : H) (ha : a.val ∈ K) : Congr (f a) 0 := by
    obtain ⟨b, hb, he⟩ := hker ha
    exact (Subtype.ext hb : b = a) ▸ he
  let b : H := ⟨y.val, hle y.prop⟩
  let a := g⁻¹*b*g
  have ha : a.val ∈ K := by
    have h := hK.conj_mem y.val y.prop g.val⁻¹
    rw [inv_inv] at h
    exact h
  have he : g*a = b*g := by unfold a; group
  have heq : inclusion H r b = inclusion K r y := rfl
  rw [← heq]
  exact hf.fixed_of_zero_conjugate he (hzero a ha) (hzero b y.prop)

omit [IsLocalRing R] in
theorem principalSL_normal (u : R) : (principalSL (n := n) u).Normal := by
  unfold principalSL Graded.gamma Graded.principal
  infer_instance

variable [Infinite R]

theorem zero_of_deep_roots (hr : Function.Injective r) (ht : t ∈ maximalIdeal R)
    (ht0 : r t ≠ 0) (hH : principalSL t ≤ H) (hf : Crossed (inclusion H r) f)
    (hd : r d ≠ 0) (hroot : ∀ i j, i ≠ j → ∀ x, Congr (f (root hH i j (d*x))) 0)
    (g : H) : Congr (f g) 0 := by
  let q := (t*d)^2
  let K : Subgroup (GL n R) := principalSL q
  have hq : q ∈ maximalIdeal R := by
    rw [show q = (t*d)*(t*d) from pow_two _]
    exact (maximalIdeal R).mul_mem_left _ ((maximalIdeal R).mul_mem_right d ht)
  have hq0 : r q ≠ 0 := by
    unfold q; rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero ht0 hd)
  have hle : K ≤ H := (principalSL_mono (show t ∣ q by
    unfold q; rw [pow_two, mul_assoc]; exact dvd_mul_right _ _)).trans hH
  exact invariants (H := K) hr hq hq0 le_rfl (f g)
    (fixed_on_normal (principalSL_normal q) hf hle (deep_in_kernel ht hH hf hroot) g)

/-- The only remaining input at this point is the linearity of the root
coefficients on the full integral parameter lattice. -/
theorem rational_of_slopes [Nonempty n] (hr : Function.Injective r) (ht : t ∈ maximalIdeal R)
    (ht0 : r t ≠ 0) (hH : principalSL t ≤ H) (hf : Crossed (inclusion H r) f)
    (hl : ∀ B : Matrix n n F, Normalized (inclusion H r) (adjust (inclusion H r) f B) →
      ∃ c, (lattice hr ht ht0 hH).Slopes (adjust (inclusion H r) f B) c) :
    ∃ A : Matrix n n F, ∀ g : H, Congr (f g) (boundary (inclusion H r) A g) := by
  let M := lattice hr ht ht0 hH
  obtain ⟨B, hB⟩ := normalize M.inj M.torus.separates hf
  obtain ⟨c, hc⟩ := hl B hB
  obtain ⟨d, hd, D, hD⟩ := M.kill_roots (hf.adjust_of B) hB hc (unit_small ht)
  refine ⟨B+D, fun g => two_adjustments ?_⟩
  exact zero_of_deep_roots hr ht ht0 hH ((hf.adjust_of B).adjust_of D) hd hD g

theorem regular_of_continuous [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace F] (hr : Function.Injective r) (ht : t ∈ maximalIdeal R)
    (ht0 : r t ≠ 0) (hH : principalSL t ≤ H) (hf : Continuous f) :
    (lattice hr ht ht0 hH).Regular f :=
  fun i j hij => (hf.comp (continuous_root hH hij)).matrix_elem i j

#print axioms rational_of_slopes
end NewProof.Diagonal
