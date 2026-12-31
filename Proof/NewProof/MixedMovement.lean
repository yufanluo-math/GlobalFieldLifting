module

public import NewProof.MixedCenters
public import NewProof.ElementaryAction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Derive the moving operation used in Lemma 8.2 from Lemma 5.2
for the finite field cut out by the width and the small cyclotomic
character. No splitting condition on the full determinant is imposed. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

variable {D U : Type} [CommGroup D] [Group U]
    {w L : ℕ} {ε : G →* (trunc I L)ˣ} {η : G →* U} {d : D →* Rˣ} {δ₀ : G →* D}
    {hm : a ≤ m} {hn : a ≤ n}


abbrev widthReading (hw : w ≤ m) (A : G →* GL ι (trunc I m)) (η : G →* U) :=
  ((GeneralLinearGroup.map (red I hw)).comp A).prod η

abbrev widthMap (hw : w ≤ m) (A : G →* GL ι (trunc I m)) (η : G →* U) :=
  (widthReading hw A η).rangeRestrict

omit [TopologicalSpace G] [DecidableEq P] in
theorem width_kernel (hw : w ≤ m) :
    (widthMap hw A η).ker = WidthKernel (layerIdeal I m) w A η := by
  apply SetLike.ext
  intro g
  change widthMap hw A η g = 1 ↔ A g ∈ principal (layerIdeal I m) w ∧ η g = 1
  rw [layer_principal I hw,MonoidHom.mem_ker]
  constructor
  · intro h
    have e : widthReading hw A η g = 1 := congrArg Subtype.val h
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  · intro h
    exact Subtype.ext (show widthReading hw A η g = 1 from Prod.ext h.1 h.2)

omit [DecidableEq P] in
theorem width_lc (hw : w ≤ m) (ha : IsLocallyConstant A) (hu : IsLocallyConstant η) :
    IsLocallyConstant (widthMap hw A η) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [((ha.comp (GeneralLinearGroup.map (n:=ι) (red I hw))).prodMk hu).eventually_eq g]
    with x hx
  exact Subtype.ext hx

omit [DecidableEq P] [TopologicalSpace G] in
theorem width_supp (hw : w ≤ m) (ha : X.Supported S A) (hu : X.Supported S η) :
    X.Supported S (widthMap hw A η) := by
  intro b hb g hg
  rw [← MonoidHom.mem_ker,width_kernel]
  exact ⟨show A g ∈ principal _ _ by rw [ha _ hb _ hg]; exact Subgroup.one_mem _,hu _ hb _ hg⟩

omit [TopologicalSpace G] [DecidableEq P] in
theorem Agree.inertia (eq : Agree hm hn A C) (su : X.Supported S A)
    (sd : X.Supported S δ₀) (hd : ∀ g, GeneralLinearGroup.det (C g) =
        Units.map (proj I n).toMonoidHom (d (δ₀ g))) :
    ∀ b, X.prime b ∉ S → ∀ g ∈ X.inertia b, C g ∈ gamma (layerIdeal I n) a := by
  intro b hb g hg
  refine ⟨?_,?_⟩
  · change C g ∈ principal (layerIdeal I n) a
    rw [layer_principal I hn,MonoidHom.mem_ker,← eq g,su b hb g hg,map_one]
  · change GeneralLinearGroup.det (C g) = 1
    rw [hd,sd b hb g hg,map_one,map_one]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Finite U] [∀ j : ℕ, Finite (trunc I j)] [Fact p.Prime]

open scoped Classical

theorem movement (hw : w ≤ a) (len : a+w = n) (hp : (p : R) ∈ I^w)
    (eq : Agree hm hn A C) (su : X.Supported S A) (sd : X.Supported S δ₀)
    (hd : ∀ g, GeneralLinearGroup.det (C g) = Units.map (proj I n).toMonoidHom (d (δ₀ g)))
    (cd : IsLocallyConstant δ₀) (ce : IsLocallyConstant ε) (se : X.Supported S ε)
    (ar : ∃ χ, NewProof.Moving.ArithmeticAt (m:=p) X (widthMap (hw.trans hm) A η) χ p S) :
    Moving p X (WidthKernel (layerIdeal I m) w A η)
      (gamma (layerIdeal I n) a) S C (δ₀.prod ε) := by
  obtain ⟨χ,th⟩ := ar
  let : Fintype (widthReading (hw.trans hm) A η).range := Fintype.ofFinite _
  have nil : layerIdeal I n ^ (a+w) = ⊥ := by
    rw [len,layerIdeal,← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  have pe : (p : trunc I n) ∈ layerIdeal I n ^ w := by
    rw [layerIdeal,← Ideal.map_pow,← map_natCast (proj I n)]
    exact Ideal.mem_map_of_mem _ hp
  have ss : X.Supported S (δ₀.prod ε) :=
    fun b hb g hg => Prod.ext (sd _ hb _ hg) (se _ hb _ hg)
  rw [← width_kernel (hw.trans hm)]
  refine NewProof.Moving.moving_gamma (Fact.out : p.Prime).two_le th
    (widthReading _ A η).rangeRestrict_surjective hw nil pe ?_
      (eq.inertia su sd hd) (cd.prodMk ce) ss
  intro g hg
  rw [width_kernel] at hg
  have hA : A g ∈ principal (layerIdeal I m) w := hg.1
  rw [layer_principal I (hw.trans hm),MonoidHom.mem_ker] at hA
  rw [layer_principal I (hw.trans hn),MonoidHom.mem_ker,← eq.weaken hw g,hA]

#print axioms movement
end NewProof.Mixed
end
