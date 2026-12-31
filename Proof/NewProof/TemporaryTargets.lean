module

public import NewProof.TemporaryDirection
public import NewProof.MixedCenters

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Preserving the integral conditions at every selected old place
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia
variable {R ι G P B : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
    {π : R} {I : Ideal R} {p a w : ℕ} {z : Rˣ} {mark : ι → B}
    {χ : G →* (ZMod p)ˣ} {inv : Invariants X p}
    {U V : X.decomp r →* GL ι R}

/-- At inactive places use the zero direction. At active places choose
both the basis from the old target and a normalized unramified character. -/
structure Choice (X : Sites G P B) (r : B) (U : X.decomp r →* GL ι R)
    (I : Ideal R) (mark : ι → B) (z : Rˣ) (χ : G →* (ZMod p)ˣ) (inv : Invariants X p) where
  C : GL ι R
  u : X.decomp r → ZMod p
  active : ∀ i, r = mark i → C ∈ principal I 1 ∧
    U (Mixed.localTame X r) = C * Trunc.pivot i z * C⁻¹ ∧
    (∀ g, Diag (C⁻¹ * U g * C)) ∧ ScalarFacts X r χ inv u
  inactive : r ∉ Set.range mark → u = 0

theorem choose_old (dist : X.Distinct mark)
    (hu : ∀ i, r = mark i → Mixed.DiagonalTarget X r I i z U)
    (ar : ∀ i, ∃ u, ScalarFacts X (mark i) χ inv u) :
    Nonempty (Choice X r U I mark z χ inv) := by
  by_cases e : r ∈ Set.range mark
  · obtain ⟨i,h⟩ := e
    obtain ⟨C,hc,hτ,hD⟩ := hu i h.symm
    have e' : ∃ u, ScalarFacts X r χ inv u := h ▸ ar i
    obtain ⟨u,fu⟩ := e'
    refine ⟨C,u,?_,fun h' => (h' ⟨i,h⟩).elim⟩
    intro j hj
    have hij : i = j := dist (congrArg X.prime (h.trans hj))
    subst j
    exact ⟨hc,hτ,hD,fu⟩
  · exact ⟨1,0,fun i hi => (e ⟨i,hi.symm⟩).elim,fun _ => rfl⟩

omit [TopologicalSpace G] in
theorem adjusted_product (C : GL ι R) (hu : ∀ x, Diag (C⁻¹ * U x * C))
    (hv : ∀ x, Diag (V x)) :
    ∃ Z : X.decomp r →* GL ι R,
      (∀ x, Z x = C * V x * C⁻¹ * U x) ∧ ∀ x, Diag (C⁻¹ * Z x * C) := by
  let U' := (MulAut.conj C⁻¹).toMonoidHom.comp U
  have he (x) : U' x = C⁻¹ * U x * C := by
    change C⁻¹ * U x * C⁻¹⁻¹ = _
    rw [inv_inv]
  have hu' (x) : Diag (U' x) := he x ▸ hu x
  let Z' := MonoidHom.mk' (fun x => V x * U' x) (by
    intro x y
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (V y),(hv y).commute (hu' x) |>.eq]
    simp only [mul_assoc])
  refine ⟨(MulAut.conj C).toMonoidHom.comp Z',fun x => ?_,fun x => ?_⟩
  · change C * (V x * U' x) * C⁻¹ = _
    rw [he]; group
  · change Diag (C⁻¹ * (C * (V x * U' x) * C⁻¹) * C)
    rw [show C⁻¹ * (C * (V x * U' x) * C⁻¹) * C = V x * U' x by group]
    exact (hv x).mul (hu' x)

variable [IsDomain R] (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)
    [Module (ZMod p) (T ι I w)] [IsLocalRing R] [IsAdicComplete I R] [∀ n, Finite (trunc I n)]

theorem Choice.realize (h : Choice X r U I mark z χ inv) (hI' : I ≠ ⊤) (ha : 1 ≤ a)
    (hc : ∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (U x)))
    (d : directions ι I w) :
    ∃ V : X.decomp r →* GL ι R, Adjusted hI hπ hw U V (placeChange h.C h.u d) ∧
      (∀ i, r = mark i → Mixed.DiagonalTarget X r I i z V) ∧
      (∀ i, r = mark i → Mixed.DiagonalChange X r I a i z U V) ∧
      (r ∉ Set.range mark → V = U) := by
  by_cases e : r ∈ Set.range mark
  · obtain ⟨i,hi⟩ := e
    obtain ⟨hC,_,hD,fr⟩ := h.active i hi.symm
    obtain ⟨V,hv,hτ,hd,hvD,hdeep,he⟩ := realize_direction hI hπ hw i hI' ha fr d
    obtain ⟨Z,hz,hzD⟩ := adjusted_product h.C hD hvD
    refine ⟨Z,⟨?_,?_,?_⟩,?_,?_,fun h' => (h' ⟨i,hi⟩).elim⟩
    · intro x
      rw [hz,map_mul,map_mul,map_mul,map_inv,hd,mul_one,mul_inv_cancel,one_mul]
    · intro n
      let C := GeneralLinearGroup.map (proj I n) h.C
      have ez : (fun x => GeneralLinearGroup.map (proj I n) (Z x)) =
          (fun x => C * GeneralLinearGroup.map (proj I n) (V x) * C⁻¹ *
            GeneralLinearGroup.map (proj I n) (U x)) := by
        funext x
        rw [hz,map_mul,map_mul,map_mul,map_inv]
      rw [ez]
      exact Moving.lc_pair (hv n) (hc n) (fun y u => C*y*C⁻¹*u)
    · intro x
      rw [hz,map_mul,map_mul,map_mul,map_inv,he,matrixKernel_action,Mixed.layer_gl]
      exact congrArg (fun v => (matrixKernel ι hI hπ hw).inc v *
        GeneralLinearGroup.map (proj I (a+w)) (U x))
        (map_smul ((traceZeroConjugation (GeneralLinearGroup.map (proj I w) h.C)).toAddMonoidHom.toZModLinearMap p)
          (h.u x) d.val)
    · intro j hj
      refine ⟨h.C,hC,?_,hzD⟩
      rw [hz,hτ _ (X.τmem r),mul_one,mul_inv_cancel,one_mul,(h.active j hj).2.1]
    · intro j hj
      refine ⟨h.C,hC,(h.active j hj).2.1,hD,?_,_,hdeep,hvD _,hz _⟩
      intro x hx
      rw [hz,hτ x hx,mul_one,mul_inv_cancel,one_mul]
  · refine ⟨U,⟨fun _ => rfl,hc,?_⟩,fun i hi => (e ⟨i,hi.symm⟩).elim,
      fun i hi => (e ⟨i,hi.symm⟩).elim,fun _ => rfl⟩
    intro x
    have he : placeChange (I:=I) (w:=w) h.C h.u d x = 0 := by
      change h.u x • traceZeroConjugation (GeneralLinearGroup.map (proj I w) h.C) d.val = 0
      rw [h.inactive e,Pi.zero_apply,zero_smul]
    rw [he,Moving.Kernel.zero,one_mul]

#print axioms Choice.realize
end NewProof.Temporary
end
