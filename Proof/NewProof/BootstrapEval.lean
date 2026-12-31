module

public import NewProof.CoefficientSection
public import NewProof.TruncTorus
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Sending the single variable to a uniformizer. Only a ring map
is needed. Its compatibility with the residue field is proved here. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R


structure Parameters (R : Type) [CommRing R] [IsLocalRing R] (π : R) (p r h : ℕ) where
  ht : 2 ≤ h
  cap : h ≤ p^r
  exponent : 3 ≤ r
  uniform : IsLocalRing.maximalIdeal R = Ideal.span {π}
  ram : (p:R) ∈ IsLocalRing.maximalIdeal R ^ h
  zeta : Rˣ
  val : zeta.val = 1+π
  pow : zeta ^ (p^r) = 1

namespace Parameters
variable (B : Parameters R π p r h)

theorem pos (B : Parameters R π p r h) : 1 ≤ h := le_trans (by decide : 1 ≤ 2) B.ht

include B in
theorem mem : π ∈ 𝔪 := B.uniform.symm ▸ Ideal.subset_span (Set.mem_singleton _)

include B in
theorem p_mem : (p:R) ∈ 𝔪 := Ideal.pow_le_self (Nat.ne_of_gt B.pos) B.ram

variable [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
  [CharP (IsLocalRing.ResidueField R) p]

def const (B : Parameters R π p r h) : κ →+* trunc 𝔪 h :=
  (Coefficient.at_height B.pos B.ram).exists.choose

theorem const_res (x : κ) : res 𝔪 B.pos (B.const x) = x :=
  (Coefficient.at_height B.pos B.ram).exists.choose_spec x

def eval (B : Parameters R π p r h) : Alg Unit κ h →+* trunc 𝔪 h :=
  substRing B.const (fun _ => proj 𝔪 h π) (layerIdeal 𝔪 h)
    (fun _ => Ideal.mem_map_of_mem _ B.mem)
    (by rw [layerIdeal,← Ideal.map_pow]; exact Ideal.map_quotient_self _)

@[simp] theorem eval_const (x : κ) : B.eval (scalar h x) = B.const x :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem eval_var (i : Unit) : B.eval (var h i) = proj 𝔪 h π :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem eval_res (x : Alg Unit κ h) : res 𝔪 B.pos (B.eval x) = residue B.pos x := by
  have e : (res 𝔪 B.pos).comp B.eval = residue B.pos := by
    apply alg_ext
    · intro a
      rw [RingHom.comp_apply,eval_const,const_res]
      exact (res_scalar (D := Unit) B.pos a).symm
    · intro i
      rw [RingHom.comp_apply,eval_var]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr B.mem).trans (res_var (k := κ) B.pos i).symm
  exact DFunLike.congr_fun e x

abbrev put (B : Parameters R π p r h) : GL ι (Alg Unit κ h) →* GL ι (trunc 𝔪 h) :=
  GeneralLinearGroup.map B.eval

theorem put_res (U : GL ι (Alg Unit κ h)) :
    GeneralLinearGroup.map (res 𝔪 B.pos) (B.put U) = resGL B.pos U := by
  apply Units.ext
  exact Matrix.ext fun _ _ => B.eval_res _

theorem put_constant (A : GL ι κ) :
    B.put (conGL Unit h A) = GeneralLinearGroup.map B.const A := by
  apply Units.ext
  exact Matrix.ext fun _ _ => B.eval_const _

theorem put_oneVar : umap B.eval (oneVar κ B.pos ()) = umap (proj 𝔪 h) B.zeta := by
  apply Units.ext
  change B.eval (1 + var h ()) = proj 𝔪 h B.zeta.val
  rw [map_add,map_one,eval_var,B.val,map_add,map_one]

theorem put_torus (z : Vec Unit (p^r)) : umap B.eval (torus Unit κ B.pos B.cap z) =
    umap (proj 𝔪 h) (cyclic B.zeta B.pow (z ())) := by
  rw [torus_val,Fintype.prod_unique,map_pow,put_oneVar,← map_pow]
  rfl

#print axioms put_torus
#print axioms put_res
end Parameters
end NewProof.Bootstrap
end
