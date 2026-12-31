module

public import NewProof.TruncShape

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Exact transport of all inertia labels and character values. A
nonempty selection of blocks sends all the marks in one block to the
desired marks and makes the discarded diagonal primes trivial. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Moving


theorem map_line {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (t : k →+* R) (t' : k →+* S) (e : ∀ a, f (t a) = t' a)
    (N : ↥(roots ι k)) : GeneralLinearGroup.map f (line x t N) = line (f x) t' N := by
  apply Units.ext
  change f.mapMatrix (line x t N).val = _
  rw [line_val,line_val,map_add,map_one]
  congr 1
  ext i l
  exact (map_mul f x _).trans (congrArg (f x * ·) (e _))

theorem red_first (hj : 1 ≤ j) (le : j ≤ h) (i : D) (u : Kind ι k) :
    redGL le (first (hj.trans le) i u) = first hj i u := by
  apply Units.ext
  change (reduce le).mapMatrix (first _ i u).val = _
  rw [first_val,map_add,map_one,red_tangent,first_val]

theorem red_extra (le : j ≤ h) (a : Tag D ι k m) (n : Bool) :
    redGL le (extraMatrix h a n) = extraMatrix j a n := by
  have e : redGL le (line (power k h a.1.val) (scalar h) a.2) =
      line (power k j a.1.val) (scalar j) a.2 :=
    map_line (reduce le) _ (scalar h) (scalar j) (red_scalar le) _
  cases n
  · exact e
  · exact (map_inv _ _).trans (congrArg Inv.inv e)

variable [DecidableEq I]

theorem spec_first (hh : 1 ≤ h) (s : Finset I) (i : D) (l : I) (u : Kind ι k) :
    specGL h s (first hh (i,l) u) = if l ∈ s then first hh i u else 1 := by
  apply Units.ext
  change (specialize h s).mapMatrix (first hh (i,l) u).val = _
  rw [first_val,map_add,map_one]
  by_cases e : l ∈ s
  · rw [if_pos e,spec_tangent e,first_val]
  · have z : (specialize h s).mapMatrix (tangent h (i,l) u) = 0 := by
      ext a b
      change specialize h s (var h (i,l) * scalar h (vector u a b)) = 0
      rw [map_mul,spec_var,assign,if_neg e,zero_mul]
    rw [z,add_zero,if_neg e,Units.val_one]

def collapseTag (a : Tag (D × I) ι k j) : Tag D ι k j :=
  (⟨a.1.val.mapDomain Prod.fst,(Finsupp.degree_mapDomain _ _).trans a.1.property⟩,a.2)

namespace Shape
def select (s : Finset I) : Shape (D × I) ι k h → Shape D ι k h
  | .zero => .zero
  | .marked (i,l) u => if l ∈ s then .marked i u else .zero
  | .extra j hj le a n => by
    classical
    exact if specialize h s (power k h a.1.val) = 0 then .zero else .extra j hj le (collapseTag a) n

theorem spec_inertia (hh : 1 ≤ h) (s : Finset I) (v : Shape (D × I) ι k h) :
    specGL h s (inertia hh v) = inertia hh (select s v) := by
  classical
  cases v with
  | zero => rw [select,inertia,map_one,inertia]
  | marked i u =>
    obtain ⟨i,l⟩ := i
    rw [inertia,spec_first,select]
    split <;> rfl
  | extra j hj le a n =>
    have e : specGL h s (line (power k h a.1.val) (scalar h) a.2) =
        line (specialize h s (power k h a.1.val)) (scalar h) a.2 :=
      map_line _ _ _ _ (fun x => spec_scalar x s) _
    rw [select]
    by_cases hz : specialize h s (power k h a.1.val) = 0
    · rw [if_pos hz]
      rw [hz,line_zero] at e
      cases n <;> simp [inertia,extraMatrix,e]
    · rw [if_neg hz]
      rw [(spec_power s a.1.val).resolve_left hz] at e
      cases n <;> simp [inertia,extraMatrix,e,collapseTag]

omit [Fintype ι] in
theorem spec_value [DecidableEq D] (s : Finset I) (v : Shape (D × I) ι k h) :
    merge m D s (value m v) = value m (select s v) := by
  cases v with
  | zero => rw [select,value,value,map_one]
  | marked i u =>
    obtain ⟨i,l⟩ := i
    cases u with
    | inl N => rw [value,map_one,select]; split <;> rfl
    | inr l' => rw [value,merge_axis,select]; split <;> rfl
  | extra j hj le a n =>
    rw [value,map_one,select]
    split <;> rfl

#print axioms spec_inertia
#print axioms spec_value
end Shape
end NewProof.Trunc
end
