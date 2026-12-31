module

public import GlobalProof.LocalFrameComparison
public import GlobalProof.LocalFrameResidue

@[expose] public section


/-!
# Identification of inertia and arithmetic Frobenius

The field maps in a comparison agree on the two realizations of every
prime-to-characteristic root of unity. These roots distinguish inertia
and determine the action on the residue field of the prolongation.
-/
noncomputable section
namespace GlobalProof.FF.LocalComparison
open ValuativeRel GroundTheory.LocalField IsLocalRing
variable {K : Type} [Field K] {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)
local notation "Ω" => AlgebraicClosure K

theorem local_root {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0) {x : Ω} (hx : x ^ m = 1) :
    ∃ y : E, C.B x = C.j y ∧ y ∈ unramifiedRoots F E := by
  let : IsSepClosed E := IsSepClosure.sep_closed F
  have hr : C.B x ∈ unramifiedRoots F (AlgebraicClosure F) :=
    mem_unramifiedRoots_iff.mpr ⟨m,hm,by rw [← map_pow,hx,map_one]⟩
  obtain ⟨n,hn,he⟩ := hr
  let : NeZero (Nat.card 𝓀[F] ^ n - 1) := ⟨by
    intro h
    have h' := natCast_card_pow_sub_one_ne_zero (K:=F) hn
    rw [h,Nat.cast_zero] at h'
    exact h' rfl⟩
  obtain ⟨z,hz⟩ := exists_isPrimitiveRoot_card_pow_sub_one (K:=F) (Ksep:=E) hn
  obtain ⟨i,_,hi⟩ := (hz.map_of_injective C.j.injective).eq_pow_of_pow_eq_one he
  refine ⟨z^i,by rw [map_pow]; exact hi.symm,n,hn,?_⟩
  rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]

theorem global_root {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0) {y : E} (hy : y^m = 1) :
    ∃ x : Ω, C.B x = C.j y ∧ x^m = 1 := by
  have hm' : (m : ResidueField a.v.val) ≠ 0 := by
    intro h
    exact hm (by rw [← map_natCast C.residue,h,map_zero])
  let : NeZero m := ⟨by rintro rfl; simp at hm⟩
  let : NeZero (m : Ω) := ⟨Point.nonzero_ambient a.w (a.nonzero_cast hm')⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  have hj : C.j y ^ m = 1 := by rw [← map_pow,hy,map_one]
  obtain ⟨i,_,hi⟩ := (hz.map_of_injective C.B.injective).eq_pow_of_pow_eq_one hj
  exact ⟨z^i,by rw [map_pow,hi],by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]⟩

variable (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
include F₀

private theorem residue_action (g : Gal(E/F)) (d : ℕ) (hd : d ≠ 0)
    (h : ∀ y ∈ unramifiedRoots F E, g y = y^d) (r : ResidueField a.w) :
    C.e g • r = r^d := by
  by_cases hr : r = 0
  · rw [hr,smul_zero,zero_pow hd]
  obtain ⟨m,x,hm,hx,rfl⟩ := a.residue_root F₀ r hr
  have hu : (m : 𝓀[F]) ≠ 0 := fun e => hm (C.residue.injective
    (by rw [map_natCast,e,map_zero]))
  have he : (x.val)^m = 1 := by
    change a.w.subtype x ^ m = 1
    rw [← map_pow,hx,map_one]
  obtain ⟨y,hy,hy'⟩ := C.local_root hu he
  have hc : C.e g • x = x^d := by
    apply a.w.subtype_injective
    rw [map_pow]
    change (C.e g).val x.val = x.val ^ d
    apply C.B.injective
    rw [C.comm g _ _ hy,h y hy',map_pow,map_pow,hy]
  rw [← ResidueField.residue_smul,hc,map_pow]

theorem inertia_iff (g : Gal(E/F)) : C.e g ∈ I a ↔ g ∈ inertiaGroup F E := by
  let : IsSepClosed E := IsSepClosure.sep_closed F
  have he : (unramifiedDegree F E).ker = inertiaGroup F E := ker_unramifiedDegree
  rw [← he,MonoidHom.mem_ker,unramifiedDegree_eq_one_iff]
  constructor
  · intro hg y hy
    obtain ⟨m,hm,hy⟩ := mem_unramifiedRoots_iff.mp hy
    obtain ⟨x,hxy,hx⟩ := C.global_root hm hy
    have hn : m ≠ 0 := by rintro rfl; simp at hm
    let z : a.w := ⟨x,a.integral_root hn hx⟩
    have hz : z^m = 1 := by
      apply a.w.subtype_injective
      rw [map_pow,map_one]
      exact hx
    have hz' : (C.e g • z)^m = 1 := by rw [← smul_pow',hz,smul_one]
    have hr : IsLocalRing.residue a.w (C.e g • z) = IsLocalRing.residue a.w z := by
      rw [ResidueField.residue_smul]
      change MulSemiringAction.toRingAut (D a) (ResidueField a.w) (C.e g) = 1 at hg
      exact DFunLike.congr_fun hg (IsLocalRing.residue a.w z)
    have hu : (m : ResidueField a.v.val) ≠ 0 := by
      intro h
      exact hm (by rw [← map_natCast C.residue,h,map_zero])
    have hf : (C.e g).val x = x :=
      congrArg a.w.subtype (unique_root (a.nonzero_cast hu) hz' hz hr)
    apply C.j.injective
    change C.j (g y) = C.j y
    rw [← C.comm g _ _ hxy,hf,hxy]
  · intro h
    change MulSemiringAction.toRingAut (D a) (ResidueField a.w) (C.e g) = 1
    apply DFunLike.ext
    intro r
    change C.e g • r = r
    simpa only [pow_one] using C.residue_action F₀ g 1 one_ne_zero (by simpa only [pow_one] using h) r

theorem frobenius_of_degree {φ : Gal(E/F)}
    (hφ : unramifiedDegree F E φ = Multiplicative.ofAdd 1) : ArithmeticFrobenius a (C.e φ) := by
  let : IsSepClosed E := IsSepClosure.sep_closed F
  intro r
  rw [C.norm_eq]
  exact C.residue_action F₀ φ _ Nat.card_pos.ne' ((unramifiedDegree_eq_ofAdd_one_iff φ).mp hφ) r

#print axioms local_root
#print axioms global_root
#print axioms inertia_iff
#print axioms frobenius_of_degree
end GlobalProof.FF.LocalComparison
end
