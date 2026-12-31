module

public import NewProof.TemporaryUnramified
public import NewProof.MixedExactBootstrap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The generator-pair formulation in §7.4 already forces the whole
local image to be diagonal. The argument uses uniqueness at finite
tame levels, and permits repeated Frobenius eigenvalues. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix NewProof.Trunc Temporary
variable {G P B R ι : Type} [Group G] [TopologicalSpace G] [CommRing R]
  [Fintype ι] [DecidableEq ι] {X : Sites G P B} {I : Ideal R} {b : B}
  {z : Rˣ} {p q m : ℕ} {U : X.decomp b →* GL ι R}

/-- The given matrices on just the two specified elements. -/
def DiagonalPair (X : Sites G P B) (b : B) (I : Ideal R) (i : ι) (z : Rˣ)
    (U : X.decomp b →* GL ι R) : Prop :=
  ∃ C ∈ principal (ι:=ι) I 1, U (localTame X b) = C * pivot i z * C⁻¹ ∧
    Diag (C⁻¹ * U (localFrob X b) * C)

theorem principal_level {g : GL ι R} (hr : GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1)
    (m : ℕ) : GeneralLinearGroup.map (proj I m) g ∈ principal (layerIdeal I m) 1 := by
  apply mem_principal.mpr
  have he : g ∈ principal I 1 := by
    rw [principal_eq_ker (show RingHom.ker (Ideal.Quotient.mk I) = I from Ideal.mk_ker)]
    exact hr
  change Deep _ _ ((proj I m).mapMatrix g.val - 1)
  rw [←map_one (proj I m).mapMatrix,←map_sub]
  intro i j
  rw [layerIdeal,←Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (mem_principal.mp he i j)

variable [IsAdicComplete I R] [∀ n, Finite (trunc I n)]

theorem PrimeData.kill_inertia (T : PrimeData X b p q) (hp : (p:R) ∈ I)
    (hc : ∀ n, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I n) (U g)))
    (hr : ∀ g : X.decomp b, (g:G) ∈ X.inertia b →
      GeneralLinearGroup.map (Ideal.Quotient.mk I) (U g) = 1) :
    T.tame.W ≤ U.ker := by
  intro g hg
  apply unit_ext I
  intro n
  rw [map_one]
  have hp' : (p:trunc I n) ∈ layerIdeal I n := by
    rw [←map_natCast (proj I n)]
    exact Ideal.mem_map_of_mem _ hp
  obtain ⟨r,hr'⟩ := principal_exponent (principal_level (hr g (T.wild _ hg)) n)
    hp' (layer_nilpotent I n)
  obtain ⟨s,hs⟩ := T.tame.wild ((GeneralLinearGroup.map (proj I n)).comp U) (hc n) _ hg
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr') (orderOf_dvd_of_pow_eq_one hs)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by rwa [(T.coprime.pow r s).gcd_eq_one] at hd))

theorem PrimeData.central (T : PrimeData X b p q) (hw : T.tame.W ≤ U.ker)
    (hc : ∀ n, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I n) (U g)))
    (D : GL ι R) (hφ : Commute D (U (localFrob X b))) (hτ : Commute D (U (localTame X b)))
    (g : X.decomp b) : Commute D (U g) := by
  show D * U g = U g * D
  apply unit_ext I
  intro n
  let r := GeneralLinearGroup.map (n:=ι) (proj I n)
  let A := r.comp U
  let C := (MulAut.conj (r D)).toMonoidHom.comp A
  have eq {x : X.decomp b} (he : Commute D (U x)) : C x = A x := by
    change r D * r (U x) * (r D)⁻¹ = r (U x)
    rw [←map_mul,he.eq,map_mul,mul_inv_cancel_right]
  have hA : T.tame.W ≤ A.ker := fun x hx =>
    (congrArg r (show U x = 1 from hw hx)).trans (map_one _)
  have hC : T.tame.W ≤ C.ker := fun x hx =>
    (congrArg (MulAut.conj (r D)) (show A x = 1 from hA hx)).trans (map_one _)
  have hm : C = A := T.tame.unique C A ((hc n).comp (MulAut.conj (r D))) (hc n) hC hA
    (eq hφ) (eq hτ)
  have he : r D * r (U g) * (r D)⁻¹ = r (U g) := DFunLike.congr_fun hm g
  rw [map_mul,map_mul]
  exact mul_inv_eq_iff_eq_mul.mp he

theorem pivot_commutes_iff [IsDomain R] (hz : z.val ≠ 1) (A : GL ι R)
    (h : ∀ i : ι, Commute (pivot i z) A) : Diag A := by
  apply (diag_iff _).mpr
  intro i j hij
  have he := congrArg (fun M : GL ι R => M.val i j) (h i).eq
  change ((pivot i z).val * A.val) i j = (A.val * (pivot i z).val) i j at he
  rw [pivot_val,add_mul,one_mul,mul_add,mul_one,Matrix.add_apply,Matrix.add_apply,
    Matrix.single_mul_apply_same,Matrix.mul_single_apply_of_ne _ _ _ _ _ hij.symm,add_zero,
    add_eq_left] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

theorem DiagonalPair.target [IsDomain R] {i : ι} (pair : DiagonalPair X b I i z U)
    (T : PrimeData X b p q) (hp : (p:R) ∈ I) (hz : z.val ≠ 1)
    (hc : ∀ n, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I n) (U g)))
    (hr : ∀ g : X.decomp b, (g:G) ∈ X.inertia b →
      GeneralLinearGroup.map (Ideal.Quotient.mk I) (U g) = 1) :
    DiagonalTarget X b I i z U := by
  obtain ⟨C,hC,hτ,hφ⟩ := pair
  have hw := T.kill_inertia hp hc hr
  refine ⟨C,hC,hτ,fun g => pivot_commutes_iff hz _ ?_⟩
  intro l
  have hD : Diag (pivot l z) := Bootstrap.Parameters.pivot_diagonal l z
  have ht : Diag (C⁻¹ * U (localTame X b) * C) := by
    rw [hτ,show C⁻¹ * (C * pivot i z * C⁻¹) * C = pivot i z by group]
    exact Bootstrap.Parameters.pivot_diagonal _ _
  have central (x) (hx : Diag (C⁻¹ * U x * C)) : Commute (C * pivot l z * C⁻¹) (U x) := by
    have hm := (hD.commute hx).conj C
    rwa [show C * (C⁻¹ * U x * C) * C⁻¹ = U x by group] at hm
  have he := (T.central hw hc _ (central _ hφ) (central _ ht) g).conj C⁻¹
  rwa [inv_inv,show C⁻¹ * (C * pivot l z * C⁻¹) * C = pivot l z by group] at he

omit [IsAdicComplete I R] [∀ n, Finite (trunc I n)] in
theorem LocalLift.residue {δ : G →* Rˣ} {A : G →* GL ι (trunc I m)}
    {ρ : G →* GL ι (R ⧸ I)} (hm : 1 ≤ m) (h : LocalLift (X.decomp b) A δ U)
    (hr : ∀ g, GeneralLinearGroup.map (res I hm) (A g) = ρ g) (x : X.decomp b) :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) (U x) = ρ x := by
  rw [←hr,←(h.1 x).1]
  rfl

#print axioms DiagonalPair.target
variable {S Sa : Finset P} {mark : ι → B} {A : G →* GL ι (trunc I m)}
  {δ : G →* Rˣ} {ρ : G →* GL ι (R ⧸ I)} {norm : P → ℕ}

structure PairTargets (X : Sites G P B) (S : Finset P) (A : G →* GL ι (trunc I m))
    (δ : G →* Rˣ) (mark : ι → B) (z : Rˣ) where
  atPrime : S → B
  at_eq : ∀ v : S, X.prime (atPrime v) = v.val
  rep : ∀ v : S, X.decomp (atPrime v) →* GL ι R
  lifts : ∀ v, LocalLift (X.decomp (atPrime v)) A δ (rep v)
  marked : ∀ v i, X.prime (atPrime v) = X.prime (mark i) →
    atPrime v = mark i ∧ DiagonalPair X (atPrime v) I i z (rep v)

def PairTargets.asSelection [IsDomain R] (D : PairTargets X S A δ mark z)
    (T : ∀ b, X.prime b ∉ Sa → PrimeData X b p (norm (X.prime b)))
    (out : ∀ i, X.prime (mark i) ∉ Sa) (hp : (p:R) ∈ I) (hz : z.val ≠ 1)
    (hm : 1 ≤ m) (hr : ∀ g, GeneralLinearGroup.map (res I hm) (A g) = ρ g)
    (hs : X.Supported Sa ρ) : Selection X S A δ mark z (fun _ _ => True) where
  atPrime := D.atPrime
  at_eq := D.at_eq
  rep := D.rep
  lifts := D.lifts
  diag := by
    intro v i hi
    obtain ⟨he,hpair⟩ := D.marked v i hi
    have ho : X.prime (D.atPrime v) ∉ Sa := fun e => out i (hi ▸ e)
    refine ⟨he,hpair.target (T _ ho) hp hz (D.lifts v).2 ?_⟩
    intro g hg
    exact ((D.lifts v).residue hm hr g).trans (hs _ ho _ hg)
  tag := fun _ => trivial

#print axioms PairTargets.asSelection
end NewProof.Mixed
