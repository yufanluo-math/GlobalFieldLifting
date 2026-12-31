module

public import NewProof.LocalRegularPair
public import NewProof.LocalSiteFamilies
public import NewProof.SelmerPrimaryTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Uniform families at all regular primes, for all branches and all
integral conjugates. The auxiliary tame presentation used at a given
site may differ from that used in the integral construction. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit IsLocalRing

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [TopologicalSpace R] [IsTopologicalRing R] {π : R} {i c : n} {w s e : ℕ}
  {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup n R}
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]
  {H G P B : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G] {X : Sites G P B} {b : B}
  {N : Subgroup H} [N.Normal] {q : ℕ} {φ τ : H}

theorem regular_family_from_source (u : PrimaryTame N φ τ p q)
    (a : H ≃* X.decomp b) (ha : Continuous a.symm)
    (af : a φ = Mixed.localFrob X b) (atame : a τ = Mixed.localTame X b)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Mixed.RegularMatrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (T : Mixed.PrimeData X b p q) (σ : X.decomp b →* GL n R) (hc : Continuous σ)
    (hr : Mixed.RegularSite X b T s hic (algebraMap ℤ_[p] R Q₀) t σ) :
    Nonempty (Family π w (AuxTame.depth s w) (Fintype.card n ^ 2 - 1) σ) := by
  obtain ⟨hn,hk,U,y,hy,hf,ht⟩ := hr
  obtain ⟨ρ,⟨F⟩,hφ,hτ,hres⟩ := regular_pair u hπ hi hw hd hic reg hn U y hy
  let η := ρ.comp a.symm.toMonoidHom
  let V : Family π w (AuxTame.depth s w) (Fintype.card n ^ 2 - 1) η :=
    F.pull a.symm.toMonoidHom a.symm.surjective ha hπ.ne_zero
  have he := V.continuous η V.center
  have hwe : T.tame.W ≤ η.ker := wild_kernel hπ hi T.coprime
    (fun A => T.tame.wild A) he (fun g _ => hres (a.symm g))
  have hf' : η (Mixed.localFrob X b) = σ (Mixed.localFrob X b) := by
    change ρ (a.symm _) = _
    rw [hf,← af,a.symm_apply_apply,hφ]
  have ht' : η (Mixed.localTame X b) = σ (Mixed.localTame X b) := by
    change ρ (a.symm _) = _
    rw [ht,← atame,a.symm_apply_apply,hτ]
  have heq := tame_equal hπ hi T.tame he hc hwe hk hf' ht'
  rw [← heq]
  exact ⟨V⟩

namespace Orientation
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {M : Orientation K} {S : Finset (Place K)}

theorem regular_family (D : M.Presentations p) (hW : ∀ v h j, (D v h j).W.Normal)
    (hs : ContainsRequired p S) (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Mixed.RegularMatrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (T : Mixed.PrimeData (M.sites Ω) b p (placeNorm ((M.sites Ω).prime b)))
    (σ : (M.sites Ω).decomp b →* GL n R) (hc : Continuous σ)
    (hr : Mixed.RegularSite (M.sites Ω) b T s hic (algebraMap ℤ_[p] R Q₀) t σ) :
    Nonempty (Family π w (AuxTame.depth s w) (Fintype.card n ^ 2 - 1) σ) := by
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v j z =>
    have hv : ¬ Above p v := fun h => hb (hs.1 v h)
    let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
    let B := D v hv (origin v j)
    let : (Selmer.Primary.kernel B p).Normal :=
      Selmer.Primary.normal B (by unfold finInertia; infer_instance) (hW v hv _) p
    have u : Unramified (finInertia v) (M.φ v) := by
      simpa only [frob,zpow_zero,mul_one] using M.unramified v j 0
    exact regular_family_from_source ((Selmer.Primary.tame B u p).shifted z) (M.finiteEquiv v j z)
      (M.continuous_finiteEquiv_symm v j z) rfl rfl hπ hi hw hd hic reg T σ hc hr

#print axioms regular_family
end Orientation
end NewProof.Local
