module

public import NewProof.TruncMarks
public import NewProof.TruncDegree
public import NewProof.ElementaryKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Specialization as a homomorphism of matrix groups, including
first-order directions and uniform bounds for arbitrary scalar readings. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Blocks
variable [DecidableEq I]

abbrev specGL (j : ℕ) (s : Finset I) : GL ι (Alg (D × I) k j) →* GL ι (Alg D k j) :=
  GeneralLinearGroup.map (specialize j s)

theorem specGL_empty (hj : 1 ≤ j) (A : GL ι (Alg (D × I) k j)) :
    specGL j ∅ A = conGL D j (resGL hj A) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => spec_empty hj _

@[simp] theorem specGL_con (s : Finset I) (A : GL ι k) :
    specGL j s (conGL (D × I) j A) = conGL D j A := by
  apply Units.ext
  exact Matrix.ext fun _ _ => spec_scalar _ s

theorem res_specGL (hj : 1 ≤ j) (s : Finset I) (A : GL ι (Alg (D × I) k j)) :
    resGL hj (specGL j s A) = resGL hj A := by
  apply Units.ext
  exact Matrix.ext fun _ _ => res_spec hj s _

theorem red_specGL (le : j ≤ h) (s : Finset I) (A : GL ι (Alg (D × I) k h)) :
    redGL le (specGL h s A) = specGL j s (redGL le A) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => red_spec le s _

theorem spec_tangent {s : Finset I} {b : I} (hb : b ∈ s) (i : D) (u : Kind ι k) :
    (specialize j s).mapMatrix (tangent j (i,b) u) = tangent j i u := by
  ext x y
  change specialize j s (var j (i,b) * scalar j (vector u x y)) = _
  rw [map_mul,retain_variable hb,spec_scalar]
  rfl

theorem Marks.specialize {G : Type} [Group G] {K : Subgroup G}
    {A : G →* GL ι (Alg (D × I) k j)} {hj : 2 ≤ j}
    (mark : Marks K A hj) {s : Finset I} (hn : s.Nonempty) :
    Marks K ((specGL j s).comp A) hj := by
  obtain ⟨b,hb⟩ := hn
  intro i u
  obtain ⟨g,hg,eg⟩ := mark (i,b) u
  refine ⟨g,hg,?_⟩
  rw [MonoidHom.comp_apply,red_specGL]
  change (Trunc.specialize 2 s).mapMatrix (redGL hj (A g)).val = _
  rw [eg,map_add,map_one,spec_tangent hb]

omit [DecidableEq I] in
abbrev actZMod (p : ℕ) (R : Type) [CommRing R] [CharP R p] : Module (ZMod p) R :=
  AddCommGroup.zmodModule fun z => by
    rw [← Nat.cast_smul_eq_nsmul R,CharP.cast_eq_zero,zero_smul]

variable [Fact p.Prime] [CharP k p] [Finite k] [Finite D]
def matrixCost (p : ℕ) [CharP k p] (D ι : Type) [Fintype ι] (hj : 1 ≤ j) : ℕ :=
  let : CharP (Alg D k j) p := char_alg hj
  let : Module (ZMod p) (Alg D k j) := actZMod _ _
  cost p (j-1) (Alg D k j) * Fintype.card (ι × ι)

theorem matrix_read (hj : 1 ≤ j) (A : GL ι (Alg (D × I) k j)) :
    Read p (matrixCost (k := k) p D ι hj) (fun s => specGL j s A) := by
  let : Finite (Alg D k j) := finite_alg
  let : CharP (Alg D k j) p := char_alg hj
  let : Module (ZMod p) (Alg D k j) := actZMod _ _
  let f : GL ι (Alg D k j) → (ι × ι) → Alg D k j := fun B xy => B.val xy.1 xy.2
  apply Read.pull f (fun _ _ e => Units.ext (Matrix.ext fun x y => congrFun e (x,y)))
  exact Read.tuple _ (fun z => read_entry (p := p) (A.val z.1 z.2))

#print axioms Marks.specialize
#print axioms matrix_read
end NewProof.Trunc
end
