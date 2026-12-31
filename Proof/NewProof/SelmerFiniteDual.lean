module

public import NewProof.SelmerCartier
public import NewProof.SelmerEvaluationAction
public import NewProof.SelmerInertia

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Actual finite Cartier duals

The twist on a group killed by pʲ is multiplication by the
representative of the cyclotomic character modulo pʲ.
-/
noncomputable section
namespace NewProof.Selmer
open LiftingAudit.SeedRootPowerLayers IsLocalRing
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

def cycloRep (j : ℕ) (u : ℤ_[p]ˣ) : ℕ := (PadicInt.toZModPow j u.val).val

structure FiniteDual {G : Type} [Group G] [TopologicalSpace G]
    (T D : Action R G) (u : G →* ℤ_[p]ˣ) (j : ℕ) where
  finiteT : Finite T.M
  finiteD : Finite D.M
  torsionT : ∀ x : T.M, p^j • x = 0
  torsionD : ∀ y : D.M, p^j • y = 0
  e : Pairing R T.M D.M RationalCircle
  perfect : Function.Bijective e.pair.flip
  twist : ∀ g x y, e.pair (T.act g x) (D.act g y) = cycloRep j (u g) • e.pair x y

variable [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℤ_[p] R]
  [CharP (ResidueField R) p] {π : R}

lemma cyclo_scalar (hπ : Irreducible π) (j : ℕ) (u : ℤ_[p]ˣ) (x : Coeff π j) :
    algebraMap ℤ_[p] R u.val • x = cycloRep j u • x := by
  have h : u.val - (cycloRep j u : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow j) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,cycloRep,ZMod.natCast_zmod_val,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  have hp : (p : R) ∈ maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hp
  have hdiv := (pow_dvd_pow_of_dvd hp j).trans (by
    have e := map_dvd (algebraMap ℤ_[p] R) h
    rw [map_sub,map_natCast,map_pow,map_natCast] at e
    exact e : (p:R)^j ∣ algebraMap ℤ_[p] R u.val - (cycloRep j u : R))
  have he : Ideal.Quotient.mk ((Ideal.span {π} : Ideal R)^j)
      (algebraMap ℤ_[p] R u.val - (cycloRep j u : R)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact hdiv
  rw [← Nat.cast_smul_eq_nsmul R,← sub_eq_zero,← sub_smul,Algebra.smul_def]
  exact (congrArg (fun z : Coeff π j => z * x) he).trans (zero_mul _)

#print axioms cyclo_scalar
end NewProof.Selmer
