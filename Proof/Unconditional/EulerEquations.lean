module

public import Unconditional.EulerCharts
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


/-!
# A uniform bound for reduced power equations

The data consist of x with a fixed linear normalization, finitely many
sections yᵢ, and the relations u^p / x ∈ Z for u = yᵢ and u = yᵢ + yⱼ.
After fixing a chart the differences of sections lie in its complement
T. The equations on differences are linear in the powers 1,u,...,u^(p−1)
and u^p / x of one of the two solutions. Their diagonal is the ordinary
linearization. The determinant bound therefore applies without using a
scheme-theoretic intersection multiplicity.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {k K I : Type} [Field k] [Field K] [Algebra k K]

abbrev Tests (I : Type) := I ⊕ (I × I)

def test (a : Tests I) (y : I → K) : K :=
  Sum.elim y (fun ij => y ij.1 + y ij.2) a

theorem test_sub (a : Tests I) (y z : I → K) :
    test a (fun i => y i - z i) = test a y - test a z := by
  cases a <;> simp [test] <;> abel

def testMap (T : Submodule k K) (a : Tests I) : (I → T) →ₗ[k] K where
  toFun d := test a fun i => (d i).val
  map_add' d e := by cases a <;> simp [test] <;> abel
  map_smul' c d := by cases a <;> simp [test,smul_add]

def slope (p : ℕ) (v w : K) : K :=
  ∑ n : Fin p, v ^ n.val * w ^ (p - 1 - n.val)

theorem slope_eq (p : ℕ) (v w : K) :
    slope p v w * (v - w) = v^p - w^p := by
  unfold slope
  rw [Fin.sum_univ_eq_sum_range (fun n => v ^ n * w ^ (p - 1 - n)),geom_sum₂_mul]

theorem slope_diag (p : ℕ) (v : K) : slope p v v = (p : K) * v ^ (p - 1) := by
  unfold slope
  rw [Fin.sum_univ_eq_sum_range (fun n => v ^ n * v ^ (p - 1 - n)),geom_sum₂_self]

variable {X T Z H : Submodule k K} {p : ℕ} {φ : X →ₗ[k] k}

abbrev Delta (φ : X →ₗ[k] k) (T : Submodule k K) (I : Type) := φ.ker × (I → T)

abbrev Features (Z H : Submodule k K) (I : Type) (p : ℕ) :=
  Tests I → Z × (Fin p → H)

def tangent (x : K) (y : I → K) (p : ℕ) (φ : X →ₗ[k] k) (T Z : Submodule k K) :=
  ∀ (dx : X) (dy : I → T), φ dx = 0 →
    (∀ a : Tests I,
      ((p : K) * test a y ^ (p-1) * testMap T a dy - dx.val * (test a y ^ p / x)) / x ∈ Z) →
    dx = 0 ∧ dy = 0

def difference (φ : X →ₗ[k] k) (T Z : Submodule k K) (p : ℕ)
    (x u : K) (y v : I → K) : Delta φ T I →ₗ[k] (Tests I → K ⧸ Z) where
  toFun d a := Z.mkQ ((slope p (test a v) (test a y) * testMap T a d.2 -
    d.1.val.val * (test a v ^ p / u)) / x)
  map_add' d e := by
    ext a
    simp only [Prod.snd_add,Prod.fst_add,Submodule.coe_add,map_add,Pi.add_apply]
    rw [← map_add Z.mkQ]
    congr 1
    ring
  map_smul' c d := by
    ext a
    simp only [Prod.smul_snd,Prod.smul_fst,Submodule.coe_smul,map_smul,Pi.smul_apply,
      RingHom.id_apply]
    rw [← map_smul Z.mkQ]
    congr 1
    simp only [Algebra.smul_def]
    ring

def featureMap (x : K) (y : I → K) (d : Delta φ T I) :
    Features Z H I p →ₗ[k] (Tests I → K ⧸ Z) where
  toFun b a := Z.mkQ (((∑ n : Fin p, ((b a).2 n).val * test a y ^ (p-1-n.val)) *
    testMap T a d.2 - d.1.val.val * (b a).1.val) / x)
  map_add' b c := by
    ext a
    simp only [Pi.add_apply,Prod.snd_add,Prod.fst_add,Submodule.coe_add,add_mul,
      Finset.sum_add_distrib]
    rw [← map_add Z.mkQ]
    congr 1
    ring
  map_smul' c b := by
    ext a
    simp only [Pi.smul_apply,Prod.smul_snd,Prod.smul_fst,Submodule.coe_smul,RingHom.id_apply]
    rw [← map_smul Z.mkQ]
    congr 1
    simp only [Algebra.smul_def,mul_assoc,← Finset.mul_sum]
    ring

theorem equations_count {J : Type} [Finite J] [Fintype I]
    [FiniteDimensional k X] [FiniteDimensional k T] [FiniteDimensional k Z]
    [FiniteDimensional k H] (x : J → X) (y : J → I → K)
    (hx : Function.Injective x) (hs : ∀ i, φ (x i) = 1)
    (hy : ∀ i j a, y j a - y i a ∈ T)
    (hz : ∀ i a, test a (y i) ^ p / (x i).val ∈ Z)
    (hh : ∀ i a (n : Fin p), test a (y i) ^ n.val ∈ H)
    (ht : ∀ i, tangent (x i).val (y i) p φ T Z) :
    Nat.card J ≤ finrank k (Features Z H I p) ^ finrank k (Delta φ T I) := by
  have hne (i : J) : (x i).val ≠ 0 := by
    intro h
    have he := hs i
    rw [show x i = 0 from Subtype.ext h,map_zero] at he
    exact zero_ne_one he
  let b (i : J) : Features Z H I p :=
    fun a => (⟨_,hz i a⟩,fun n => ⟨_,hh i a n⟩)
  let A (i j : J) := difference φ T Z p (x i).val (x j).val (y i) (y j)
  refine diagonal_count (k:=k) (I:=J) (D:=Delta φ T I) (E:=Features Z H I p)
    (W:=Tests I → K ⧸ Z) b A ?_ ?_ ?_
  · rintro i ⟨dx,dy⟩ h
    have he := ht i dx.val dy dx.property (fun a => by
      have hh := congrFun h a
      simp only [A,difference,LinearMap.coe_mk,AddHom.coe_mk,slope_diag,Pi.zero_apply,
        Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hh
      exact hh)
    exact Prod.ext (Subtype.ext he.1) he.2
  · intro i j hij
    let dx : φ.ker := ⟨x j - x i,by rw [LinearMap.mem_ker,map_sub,hs,hs,sub_self]⟩
    let dy (a : I) : T := ⟨_,hy i j a⟩
    refine ⟨(dx,dy),fun he => hij ?_,?_⟩
    · exact (hx (sub_eq_zero.mp (congrArg (fun w : Delta φ T I => w.1.val) he))).symm
    ext a
    change Z.mkQ ((slope p (test a (y j)) (test a (y i)) * test a (fun l => y j l - y i l) -
      ((x j).val - (x i).val) * (test a (y j) ^ p / (x j).val)) / (x i).val) = 0
    rw [test_sub,slope_eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    convert Z.sub_mem (hz j a) (hz i a) using 1
    field_simp [hne i,hne j]
    ring
  · exact fun i d => ⟨featureMap (x i).val (y i) d,fun _ => rfl⟩

#print axioms equations_count
end GlobalProof.FF.EulerGrowth
end
