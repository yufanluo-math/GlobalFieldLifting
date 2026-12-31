module

public import NewProof.TruncCharacters

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The determinant character in the truncated polynomial ring. Both
change of height and forgetting a collection of blocks commute with
the character, without any independence assumption on the inputs. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Blocks Finset
variable {E : Type} [Group E]
variable [Fact p.Prime] [CharP k p] 


abbrev umap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) := Units.map f.toMonoidHom

def oneVar (k : Type) [Field k] (hh : 1 ≤ h) (i : D) : (Alg D k h)ˣ :=
  (unit_of_residue hh (show residue hh (1 + var (k := k) h i) ≠ 0 by
    rw [map_add,map_one,res_var,add_zero]; exact one_ne_zero)).unit

@[simp] theorem var_val (hh : 1 ≤ h) (i : D) :
    (oneVar k hh i).val = 1 + var h i := rfl

theorem var_pow (hh : 1 ≤ h) (hr : h ≤ p^r) (i : D) : (oneVar k hh i)^(p^r) = 1 := by
  let : CharP (Alg D k h) p := char_alg hh
  apply Units.ext
  refine (map_pow (Units.coeHom _) (oneVar k hh i) (p^r)).trans ?_
  change (1 + var (k := k) h i) ^ (p^r) = 1
  rw [add_pow_char_pow,one_pow,
    high_zero (Ideal.pow_mem_pow (var_mem i) _) hr,add_zero]

theorem red_oneVar (hj : 1 ≤ j) (le : j ≤ h) (i : D) :
    umap (reduce le) (oneVar k (hj.trans le) i) = oneVar k hj i := by
  apply Units.ext
  exact (map_add (reduce le) 1 _).trans (by rw [map_one,red_var]; rfl)

theorem spec_oneVar [DecidableEq I] (hh : 1 ≤ h) (s : Finset I) (i : D) (b : I) :
    umap (specialize h s) (oneVar k hh (i,b)) = if b ∈ s then oneVar k hh i else 1 := by
  apply Units.ext
  change specialize h s (1 + var h (i,b)) = _
  rw [map_add,map_one,spec_var]
  by_cases e : b ∈ s <;> simp [assign,e]

variable [Fintype D]

def torus (D k : Type) [Fintype D] [Field k] [CharP k p] (hh : 1 ≤ h) (hr : h ≤ p^r) :
    Vec D (p^r) →* (Alg D k h)ˣ where
  toFun b := ∏ i, cyclic (oneVar k hh i) (var_pow hh hr i) (b i)
  map_one' := by simp
  map_mul' x y := by simp [prod_mul_distrib]

theorem torus_val (hh : 1 ≤ h) (hr : h ≤ p^r) (b : Vec D (p^r)) :
    torus D k hh hr b = ∏ i, oneVar k hh i ^ (b i).toAdd.val := rfl

theorem torus_axis [DecidableEq D] (hh : 1 ≤ h) (hr : h ≤ p^r) (i : D) :
    torus D k hh hr (axis (p^r) i) = oneVar k hh i := by
  change (∏ l, cyclic (oneVar k hh l) (var_pow hh hr l) (axis (p^r) i l)) = _
  rw [prod_eq_single i]
  · rw [axis,Pi.mulSingle_eq_same,cyclic_at_one]
  · intro l _ hl
    rw [axis,Pi.mulSingle_eq_of_ne hl,map_one]
  · simp

theorem red_torus (hj : 1 ≤ j) (le : j ≤ h) (hr : h ≤ p^r) (b : Vec D (p^r)) :
    umap (reduce le) (torus D k (hj.trans le) hr b) = torus D k hj (le.trans hr) b := by
  rw [torus_val,torus_val,map_prod]
  exact prod_congr rfl fun _ _ => by rw [map_pow,red_oneVar hj]

theorem spec_torus [Fintype I] [DecidableEq I] (hh : 1 ≤ h) (hr : h ≤ p^r) (s : Finset I)
    (b : Vec (D × I) (p^r)) :
    umap (specialize h s) (torus (D × I) k hh hr b) = torus D k hh hr (merge (p^r) D s b) := by
  rw [torus_val,Fintype.prod_prod_type,map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_prod]
  change _ = cyclic (oneVar k hh i) (var_pow hh hr i) (∏ l ∈ s, b (i,l))
  rw [map_prod,← Finset.prod_ite_mem_eq s]
  apply prod_congr rfl
  intro l _
  rw [map_pow,spec_oneVar]
  by_cases e : l ∈ s
  · rw [if_pos e,if_pos e]
    rfl
  · rw [if_neg e,if_neg e,one_pow]

#print axioms var_pow
#print axioms spec_torus
end NewProof.Trunc
end
