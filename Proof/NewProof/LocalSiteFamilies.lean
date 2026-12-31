module

public import NewProof.LocalPrimeData
public import NewProof.LocalMarkedFamily
public import NewProof.LocalPull
public import NewProof.DiagonalTarget

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Concrete decomposition group versions of the fixed-inertia family
and its uniform marked-prime specialization. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing

variable {G H R ι : Type} [CommRing R] [IsDomain R] [TopologicalSpace R]
  [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {π : R} {w d t : ℕ} {σ : H →* GL ι R}

theorem family_from_source (e : G ≃* H) (he : Continuous e.symm) (hp : π ≠ 0)
    (h : Nonempty (Family π w d t (σ.comp e.toMonoidHom))) :
    Nonempty (Family π w d t σ) := by
  obtain ⟨F⟩ := h
  have heq : (σ.comp e.toMonoidHom).comp e.symm.toMonoidHom = σ :=
    MonoidHom.ext fun g => congrArg σ (e.apply_symm_apply g)
  exact heq ▸ (show Nonempty (Family π w d t ((σ.comp e.toMonoidHom).comp e.symm.toMonoidHom)) from
    ⟨F.pull e.symm.toMonoidHom e.symm.surjective he hp⟩)

namespace Orientation
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  [IsDiscreteValuationRing R] [CharZero R] [Nonempty ι] [IsTopologicalRing R]
  [T2Space R] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
  {M : Orientation K} {p : ℕ} [Fact p.Prime] {S : Finset (Place K)}

theorem finite_family (M : Orientation K) (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ)
    (hp : Irreducible π) (hi : IsAdic (maximalIdeal R)) (w : ℕ)
    (σ : (M.sites Ω).decomp (.finite v i z) →* GL ι R) (hc : Continuous σ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  let : (finInertia v).Normal := by unfold finInertia; infer_instance
  let e := M.finiteEquiv v i z
  obtain ⟨d,hd,h⟩ := NewProof.Local.away_family (M.unramified v i z) hp hi w
    (σ.comp e.toMonoidHom) (hc.comp (M.continuous_finiteEquiv v i z))
  exact ⟨d,hd,family_from_source e (M.continuous_finiteEquiv_symm v i z) hp.ne_zero h⟩

omit [Fact p.Prime] in
theorem away_family (hs : ContainsRequired p S) (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S)
    (hp : Irreducible π) (hi : IsAdic (maximalIdeal R)) (w : ℕ)
    (σ : (M.sites Ω).decomp b →* GL ι R) (hc : Continuous σ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v i z =>
    exact M.finite_family v i z hp hi w σ hc

variable [CharP (ResidueField R) p]
theorem marked_family (D : Presentations M p) (hs : ContainsRequired p S)
    (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S)
    (hp : Irreducible π) (hi : IsAdic (maximalIdeal R)) (w : ℕ) (j : ι) (a : Rˣ) :
    ∃ d, w ≤ d ∧ ∀ σ : (M.sites Ω).decomp b →* GL ι R, Continuous σ →
      (∀ g : (M.sites Ω).decomp b, g.val ∈ (M.sites Ω).inertia b →
        GeneralLinearGroup.map (residue R) (σ g) = 1) →
      Mixed.DiagonalTarget (M.sites Ω) b (maximalIdeal R) j a σ →
      Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v i z =>
    let : (finInertia v).Normal := by unfold finInertia; infer_instance
    have hv : ¬ Above p v := fun h => hb (hs.1 v h)
    have u : Unramified (finInertia v) (M.φ v) := by
      simpa only [frob,zpow_zero,mul_one] using M.unramified v i 0
    obtain ⟨d,hd,h⟩ := marked_inertia (D v hv (origin v i)) u (norm_coprime v hv) hp hi w
      (NewProof.Trunc.pivot j a)
    refine ⟨d,hd,?_⟩
    rintro σ hc hr ⟨C,_,ht,_⟩
    let e := M.finiteEquiv v i z
    apply family_from_source e (M.continuous_finiteEquiv_symm v i z) hp.ne_zero
    exact h _ (hc.comp (M.continuous_finiteEquiv v i z))
      (fun g hg => hr (e g) ((M.finiteEquiv_inertia v i z g).mpr hg)) ⟨C,ht⟩

#print axioms away_family
#print axioms marked_family
end Orientation
end NewProof.Local
