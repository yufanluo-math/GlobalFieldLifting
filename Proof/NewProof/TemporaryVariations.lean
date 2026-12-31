module

public import NewProof.TemporaryTargets
public import NewProof.DiagonalCup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Extracting an inertia test from orthogonality to the local variations

Each test uses a single supported change. The calculation is performed in
the prime-field dual with its nontrivial cyclotomic action.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia Finset
variable {R ι G P B Γ J L : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [Group J] {X : Sites G P B} {r : B}
    {I : Ideal R} {p w : ℕ} {z : Rˣ} {mark : ι → B} {S : Finset P}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p} {D : G →* J}
    {Q : Γ →* GL ι (trunc I w)} [Module (ZMod p) (T ι I w)]
    {t : L → B} {U : ∀ i, X.decomp (t i) →* GL ι R}

def spaceChange (W : ∀ i, Choice X (t i) (U i) I mark z (χ.comp σ) inv)
    (w : ℕ) [Module (ZMod p) (T ι I w)] :
    (L → directions ι I w) →+ Locals X t (T ι I w) where
  toFun u i := placeChange (W i).C (W i).u (u i)
  map_zero' := by funext i; exact map_zero _
  map_add' _ _ := by funext i; exact map_add _ _ _

variable [Fintype L] [DecidableEq P]

theorem individual (W : ∀ i, Choice X (t i) (U i) I mark z (χ.comp σ) inv)
    (ψ : subtests D X σ (action p Q) χ (places X t))
    (hψ : ∀ u, variation D σ (action p Q) χ inv t (spaceChange W w) u ψ = 0)
    (i : L) (d : directions ι I w) :
    inv (t i) (cup X σ (action p Q) χ (t i) (placeChange (W i).C (W i).u d) ψ.val.val) = 0 := by
  classical
  specialize hψ (Pi.single i d)
  simp only [variation,spaceChange,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at hψ
  rw [sum_eq_single_of_mem i (mem_univ i),Pi.single_eq_same] at hψ
  · exact hψ
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,map_zero]
    rw [show cup X σ (action p Q) χ (t j) 0 ψ.val.val = 0 by
      funext x y; simp [cup,ev],map_zero]

omit [TopologicalSpace G] [DecidableEq P] in
theorem fixed_directions {V : X.decomp r →* GL ι R} {C : GL ι R}
    (hC : ∀ x, Diag (C⁻¹ * V x * C))
    (hQ : ∀ x : X.decomp r, Q (σ x) = GeneralLinearGroup.map (proj I w) (V x))
    (d : directions ι I w) (x : X.decomp r) :
    action p Q (σ x)⁻¹ (traceZeroConjugation (GeneralLinearGroup.map (proj I w) C) d.val) =
      traceZeroConjugation (GeneralLinearGroup.map (proj I w) C) d.val := by
  obtain ⟨a,ha⟩ := hC x⁻¹
  have he := congrArg (Diagonal.ad (GeneralLinearGroup.map (proj I w) C))
    (Diagonal.ad_diagonal_map (proj I w) _ a ha d.val.val d.property)
  rw [← Diagonal.ad_mul,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    map_mul,Diagonal.ad_mul] at he
  rw [← map_inv,← Subgroup.coe_inv]
  change traceZeroConjugation (Q (σ (x⁻¹ : X.decomp r))) _ = _
  rw [hQ]
  exact Subtype.ext he

variable [Fact p.Prime]

omit [DecidableEq P] in
theorem pairing_local {V : X.decomp r →* GL ι R} {C : GL ι R} {u : X.decomp r → ZMod p}
    (hC : ∀ x, Diag (C⁻¹ * V x * C)) (ar : ScalarFacts X r (χ.comp σ) inv u)
    (hQ : ∀ x : X.decomp r, Q (σ x) = GeneralLinearGroup.map (proj I w) (V x))
    (ψ : tests X σ (action p Q) χ S) (d : directions ι I w) :
    inv r (cup X σ (action p Q) χ r (placeChange C u d) ψ.val) =
      ψ.val (X.τ r) (traceZeroConjugation (GeneralLinearGroup.map (proj I w) C) d.val) := by
  obtain ⟨E,_,⟨hk⟩⟩ := ar.kum
  let v := traceZeroConjugation (GeneralLinearGroup.map (proj I w) C) d.val
  let κ := fun x : X.decomp r => ψ.val x v
  have hκ (x y : X.decomp r) :
      κ (x*y) = κ x + (χ (σ x)).val * κ y := by
    unfold κ v
    rw [Subgroup.coe_mul,ψ.property.2.1,fixed_directions hC hQ]
  have he : cup X σ (action p Q) χ r (placeChange C u d) ψ.val =
      fun x y : X.decomp r => u x * ((χ (σ x)).val * κ y) := by
    funext x y
    change (χ (σ x)).val * ψ.val y (action p Q (σ x)⁻¹ (u x • v)) = _
    rw [map_smul,show action p Q (σ x)⁻¹ v = v from fixed_directions hC hQ d x,
      map_smul,smul_eq_mul,mul_left_comm]
  rw [he]
  exact hk.fixed (κ:=κ)
    ((ψ.property.1.comp_continuous continuous_subtype_val).comp (fun e => e v)) hκ

theorem test_zero (W : ∀ i, Choice X (t i) (U i) I mark z (χ.comp σ) inv)
    (hQ : ∀ i, ∀ x : X.decomp (t i), Q (σ x) = GeneralLinearGroup.map (proj I w) (U i x))
    (ψ : subtests D X σ (action p Q) χ (places X t))
    (hψ : ∀ u, variation D σ (action p Q) χ inv t (spaceChange W w) u ψ = 0)
    (i : L) (j : ι) (hij : t i = mark j) (d : directions ι I w) :
    ψ.val.val (X.τ (t i)) (traceZeroConjugation (GeneralLinearGroup.map (proj I w) (W i).C) d.val) = 0 := by
  obtain ⟨_,_,hC,ar⟩ := (W i).active j hij
  exact (pairing_local hC ar (hQ i) ψ.val d).symm.trans (individual W ψ hψ i d)

#print axioms test_zero
end NewProof.Temporary
end
