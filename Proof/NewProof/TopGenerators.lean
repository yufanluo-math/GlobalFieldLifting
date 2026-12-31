module

public import NewProof.TopRoots
public import NewProof.RootMatrix
public import NewProof.TruncMonomial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Explicit finite families spanning the exact kernel, with one generator
for each degree-j monomial and each rank-one root. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving Matrix
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}


abbrev Tag (D ι k : Type) [DecidableEq ι] [Field k] (j : ℕ) :=
  {l : D →₀ ℕ // Finsupp.degree l = j} × ↥(roots ι k)

theorem finite_tags [Finite D] [Finite k] : Finite (Tag D ι k j) := by
  let : Finite {l : D →₀ ℕ // Finsupp.degree l < j+1} := Finsupp.finite_of_degree_lt (j+1)
  let : Finite {l : D →₀ ℕ // Finsupp.degree l = j} :=
    Finite.of_injective
      (fun l : {l : D →₀ ℕ // Finsupp.degree l = j} =>
       (⟨l.val,by rw [l.property]; omega⟩ : {l : D →₀ ℕ // Finsupp.degree l < j+1}))
      (fun _ _ e => Subtype.ext (congrArg (fun z : {l : D →₀ ℕ // Finsupp.degree l < j+1} => z.val) e))
  unfold Tag
  infer_instance

def generator (a : Tag D ι k j) : GL ι (Alg D k (j+1)) :=
  line (power k (j+1) a.1.val) (scalar (j+1)) a.2

theorem generator_mem (a : Tag D ι k j) : generator a ∈ gamma (aug D k (j+1)) j := by
  have ha := power_mem k (j+1) a.1.val
  rw [a.1.property] at ha
  apply mem_gamma.mpr
  refine ⟨?_,line_det _ _ _⟩
  rw [generator,line_val,add_sub_cancel_left]
  exact fun i l => (aug D k (j+1) ^ j).mul_mem_right _ ha

variable [NeZero p] [Module (ZMod p) k]
  {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  (u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j))

def generated (u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j)) (W : Submodule (ZMod p) M) :
    Subgroup (GL ι (Alg D k (j+1))) where
  carrier := u.inc '' (W : Set M)
  one_mem' := ⟨0,W.zero_mem,u.zero⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,W.add_mem ha hb,u.add _ _⟩
  inv_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,W.neg_mem ha,u.neg _⟩

include u in
theorem top_span (i₀ : ι) (hj : 1 ≤ j) :
    ∃ v : Tag D ι k j → M, (∀ a, u.inc (v a) = generator a) ∧
      Submodule.span (ZMod p) (Set.range v) = ⊤ := by
  choose v hv using fun a : Tag D ι k j => u.onto _ (generator_mem a)
  let W := Submodule.span (ZMod p) (Set.range v)
  let H := generated u W
  have le : H ≤ gamma (aug D k (j+1)) j := by
    rintro _ ⟨z,_,rfl⟩
    exact u.mem z
  have eq : H = gamma (aug D k (j+1)) j := by
    apply roots_generate (p := p) i₀ hj (residue_ker (Nat.le_add_left 1 j)).le
      (res_scalar (Nat.le_add_left 1 j)) (span_power D k (j+1) j) (aug_zero _ _ _) le
    rintro _ ⟨l,hl,rfl⟩ N hN
    let a : Tag D ι k j := (⟨l,hl⟩,⟨N,hN⟩)
    have hg : generator a ∈ H :=
      ⟨v a,Submodule.subset_span (Set.mem_range_self a),hv a⟩
    have ha := (mem_gamma.mp (generator_mem a)).1
    rw [generator,line_val,add_sub_cancel_left] at ha
    refine ⟨ha,generator a,hg,?_⟩
    rw [generator,line_val,add_sub_cancel_left]
    exact (show Deep _ _ (_ - _) from by rw [sub_self]; exact Deep.zero)
  refine ⟨v,hv,eq_top_iff.mpr ?_⟩
  intro x _
  have hx : u.inc x ∈ H := eq.symm ▸ u.mem x
  obtain ⟨y,hy,he⟩ := hx
  exact u.inj he ▸ hy

#print axioms top_span
end NewProof.Trunc
end
