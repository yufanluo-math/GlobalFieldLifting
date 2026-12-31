module

public import Unconditional.GlobalCochainDescent
public import GlobalProof.Finiteness
public import GlobalProof.Frob

@[expose] public section


/-!
# Detection at the added primes

For a finite family of locally constant primitives on the absolute
group, include in T all primes where the family is nonconstant on
inertia. Descent then need only be tested on one tame generator for
each prime of T outside S.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof.Selmer
open scoped Topology Classical
set_option maxHeartbeats 960000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 95000
set_option Elab.async false

variable {K : Type} [Field K] {B : Type} [AddCommGroup B]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => places K

def Quiet (f : Γ → B) (v : FinPrime K) : Prop :=
  ∀ g ∈ I (base v), f g.val = f 1

section
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) K] [FunctionField k K]
include k

omit [AddCommGroup B] in
theorem finite_nonquiet {f : Γ → B} (hc : IsLocallyConstant f) :
    {v : FinPrime K | ¬ Quiet f v}.Finite := by
  let U : Set Γ := {g | f g = f 1}
  have hU : U ∈ 𝓝 1 := (hc.isOpen_fiber (f 1)).mem_nhds rfl
  rw [krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis K D
  refine (Set.finite_iUnion (fun i => finite_movedByInertia k (b i : AlgebraicClosure K))).subset ?_
  intro v hv
  by_contra hs
  apply hv
  intro g hg
  have hall (i) : g.val (b i : AlgebraicClosure K) = (b i : AlgebraicClosure K) := by
    by_contra he
    exact hs (Set.mem_iUnion.mpr ⟨i,(base v).w,(base v).liesOver,g,hg,he⟩)
  apply hD
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : AlgebraicClosure K) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq,map_sum]
  simp only [map_smul,hall]

omit [AddCommGroup B] in
theorem common_support (S : Finset (FinPrime K)) {J : Type} [Finite J]
    (f : J → Γ → B) (lc : ∀ j, IsLocallyConstant (f j)) :
    ∃ T : Finset (FinPrime K), S ⊆ T ∧ ∀ j, ∀ v ∉ T, Quiet (f j) v := by
  have h := Set.finite_iUnion (fun i => finite_nonquiet k (lc i))
  refine ⟨S ∪ h.toFinset,Finset.subset_union_left,?_⟩
  intro j v hv
  by_contra hn
  exact hv (Finset.mem_union.mpr (Or.inr (h.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j,hn⟩))))

end

variable (M : Frame K) {p : ℕ} [Fact p.Prime] (c : Cross K p)
  {S T : Finset (FinPrime K)}

def valueAt (f : Γ → B) (v : FinPrime K) : B := f (M.τ (base v)).val - f 1

include c in
theorem quiet_of_value (e : B ≃+ ZMod p) {f : Γ → B} (hf : Primitive Y S f)
    (lc : IsLocallyConstant f) (v : FinPrime K) (hv : v ∉ S) (he : valueAt M f v = 0) :
    Quiet f v := by
  let t (g : D (base v)) := f g.val - f 1
  let F (g : D (base v)) := Multiplicative.ofAdd (e (t g))
  have hc : IsLocallyConstant F :=
    ((lc.comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const (f 1))).comp
      (fun a => Multiplicative.ofAdd (e a))
  have hm : ∀ a ∈ I (base v), ∀ b ∈ I (base v), F (a*b) = F a * F b := by
    intro a _ b hb
    have eq := (hf.mixed a.val b.val ((places K).kill S v hv b hb)).1
    have ha : t (a*b) = t a + t b := by
      change f (a.val*b.val) - f 1 = (f a.val - f 1) + (f b.val - f 1)
      rw [eq]
      abel
    unfold F
    rw [ha,map_add]
    rfl
  have hk : ∀ a ∈ I (base v), F a ^ (p^1) = 1 := by
    intro a _
    rw [pow_one]
    unfold F
    rw [← ofAdd_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl
  have hτ : F (M.τ (base v)) = 1 := by
    change Multiplicative.ofAdd (e (valueAt M f v)) = 1
    rw [he,map_zero]
    rfl
  intro g hg
  have h := (M.tame (base v)).p_generator (M.coprime v c.pos c.ne) F hc hm 1 hk hτ g hg
  exact sub_eq_zero.mp (e.injective
    ((congrArg Multiplicative.toAdd h).trans (map_zero e).symm))

include c in
theorem descend_difference (e : B ≃+ ZMod p)
    {f t : Γ → B} (hf : Primitive Y S f) (ht : Primitive Y S t)
    (lf : IsLocallyConstant f) (lt : IsLocallyConstant t)
    (qf : ∀ v ∉ T, Quiet f v) (qt : ∀ v ∉ T, Quiet t v)
    (h : ∀ v ∈ T \ S, valueAt M f v = valueAt M t v) :
    ∃ F : (places K).group S → B, IsLocallyConstant F ∧ ∀ g, F ((places K).proj S g) = f g - t g := by
  refine (hf.sub ht).descend (lf.sub lt) ?_
  intro v hv
  by_cases hT : v ∈ T
  · have he := h v (Finset.mem_sdiff.mpr ⟨hT,hv⟩)
    apply quiet_of_value M c e (hf.sub ht) (lf.sub lt) v hv
    unfold valueAt at *
    dsimp only
    rw [show f (M.τ (base v)).val - t (M.τ (base v)).val - (f 1 - t 1) =
         (f (M.τ (base v)).val - f 1) - (t (M.τ (base v)).val - t 1) from by abel,
      he,sub_self]
  · intro g hg
    exact congrArg₂ (· - ·) (qf v hT g hg) (qt v hT g hg)

#print axioms descend_difference
end GlobalProof.FF.Kummer
end
