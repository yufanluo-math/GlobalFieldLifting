module

public import NewProof.LocalStabilizer
public import NewProof.LocalMultiplicity
public import NewProof.LocalOrbitRecords

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! General inertia in §4.1. The two hypotheses of the orbit assembly on
the original kernel are proved here for all characteristics, including 2.
Only tame presentations in open subgroups and the pro-prime-to-p property
of P are used as input about local Galois groups. -/
noncomputable section
namespace NewProof.Local
open Graded Matrix IsLocalRing Orbit LiftingCharZero.CHT

section Coordinates
variable {k ι W Γ : Type} [Field k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup W] [Module k W] [Group Γ]

theorem schur_in_basis (b : Module.Basis ι k W) (τ : Γ →* (W ≃ₗ[k] W))
    (hs : ∀ F : Module.End k W, (∀ g x, F (τ g x) = τ g (F x)) →
      ∃ c : k, F = c • LinearMap.id) : Schur ((basisMatrixAut b).comp τ) := by
  let e := LinearMap.toMatrixAlgEquiv b
  intro X hX
  have h (g : Γ) : e.symm X * (τ g).toLinearMap = (τ g).toLinearMap * e.symm X := by
    apply e.injective
    rw [map_mul,map_mul,AlgEquiv.apply_symm_apply]
    exact hX g
  obtain ⟨c,hc⟩ := hs (e.symm X) (fun g x => DFunLike.congr_fun (h g) x)
  refine ⟨c,?_⟩
  change e.symm X = c • (1 : Module.End k W) at hc
  rw [← e.apply_symm_apply X,hc,map_smul,map_one]

end Coordinates
variable {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p] {P : Subgroup G} [P.Normal]
  {t : (ResidueField R)ˣ →* Rˣ}

/-- Standard tame structure. For a finite prime away from p, every
finite extension has residue norm q prime to p and tame generators on
the quotient by its prime-to-p inertia kernel. -/
structure TameData (P : Subgroup G) (p : ℕ) : Prop where
  primeTo : ProPrimeTo P p
  opens : ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∃ (φ τ : H) (q : ℕ), ¬ p ∣ q ∧ PrimaryTame (P.comap H.subtype) φ τ p q

theorem TameData.constituent [CompactSpace G] [TotallyDisconnectedSpace G]
    [TopologicalSpace R] (u : TameData P p) (ht : ∀ x, residue R (t x).val = x.val) :
    IntegralConstituentExtensionsOnOriginalKernel433 P p (residue R) t := by
  intro W ι _ _ _ _ _ _ τ _ H ho b i hc _ hs
  let f := (basisMatrixAut b).comp τ
  have hf := ((IsLocallyConstant.iff_continuous τ).mpr hc).comp (basisMatrixAut b)
  have hstable (g : H) : ∃ V : GL ι (ResidueField R), ∀ y,
      f (MulAut.conjNormal g.val y) * V = V * f y := by
    obtain ⟨X,hX⟩ := g.property
    refine ⟨basisMatrixAut b X,fun y => ?_⟩
    change basisMatrixAut b (τ _) * _ = _ * basisMatrixAut b (τ _)
    rw [← map_mul,← map_mul,(mul_inv_eq_iff_eq_mul.mp (hX y)).symm]
  obtain ⟨φ,z,q,_,h⟩ := u.opens H ho
  obtain ⟨L,hL,hd,hr⟩ := h.stabilizer (le_residualConstituentTypeStabilizer P τ)
    ho u.primeTo i t ht f hf (schur_in_basis b τ hs) hstable
  let v := GeneralLinearGroup.map (n:=ι) (residue R)
  let D := (basisLinearAut b).comp (v.comp L)
  have hD (g : H) : basisMatrixAut b (D g) = v (L g) :=
    basisMatrixAut_basisLinearAut b _
  refine ⟨L,D,hL.continuous,((hL.comp v).comp (basisLinearAut b)).continuous,?_,
    DFunLike.ext _ _ fun g => (hD g).symm,?_⟩
  · apply MonoidHom.ext
    intro x
    change basisLinearAut b (GeneralLinearGroup.map (residue R) (L _)) = _
    rw [hr]
    exact basisLinearAut_basisMatrixAut b (τ x)
  · intro g
    rw [hD,GeneralLinearGroup.map_det]
    exact hd g

variable [TopologicalSpace R] [∀ n, Finite (trunc (maximalIdeal R) n)]

omit [Fact p.Prime] [Finite (ResidueField R)] [TopologicalSpace R]
  [∀ n, Finite (trunc (maximalIdeal R) n)] in
theorem norm_choice_of_primes (ht : ∀ x, residue R (t x).val = x.val)
    (hdyadic : p = 2 → ∃ (i : Rˣ) (z : ResidueField R), i.val^2 = -1 ∧ z^2+z = 1) :
    ∀ q : ℕ, ¬ p ∣ q → NormChoice t q := by
  intro q hq
  by_cases he : p = 2
  · subst p
    obtain ⟨i,z,hi,hz⟩ := hdyadic rfl
    exact dyadic_norm t i hi z hz hq
  · have h2 : ¬ p ∣ 2 := by
      intro h
      exact he ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left
        (fun e => by subst p; exact CharP.char_ne_one (ResidueField R) 1 rfl))
    exact odd_norm ht (by simpa using unit_of_order_prime_to R h2) (unit_of_order_prime_to R hq)

theorem TameData.multiplicities (u : TameData P p) (hi : IsAdic (maximalIdeal R))
    (ht : ∀ x, residue R (t x).val = x.val) (hn : ∀ q : ℕ, ¬ p ∣ q → NormChoice t q) :
    IntegralMultiplicityExtensionsOnOriginalKernel433 P (residue R) t := by
  intro C _ _ _ _ _ H M A ha
  obtain ⟨φ,z,q,hq,h⟩ := u.opens H.toSubgroup H.isOpen
  let π := QuotientGroup.mk' M
  have hc : IsLocallyConstant (A.comp π) :=
    (IsLocallyConstant.iff_continuous _).mpr (ha.comp continuous_quotient_mk')
  have hM : M ≤ (A.comp π).ker := by
    intro x hx
    change A (π x) = 1
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx,map_one]
  obtain ⟨n,m,b,U,hU,hP,_,hr,hd⟩ := h.multiplicity hi ht (hn q hq) hc hM
  let V := QuotientGroup.lift M U hP
  refine ⟨n,m,b,V,continuous_quot_lift _ hU,?_,?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun hr y
  · intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    exact hd y

end NewProof.Local
