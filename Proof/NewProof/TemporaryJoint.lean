module

public import NewProof.DiagonalTriples
public import NewProof.MixedFactor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The small quotient and the full joint quotient

Even though the coefficient unit group can be infinite, the actual
determinant takes values in a finite subgroup. No extension of either
of the two character readings to the entire ambient group is made.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded Diagonal Mixed
variable {R ι G P B U E D : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [CommGroup E] [CommGroup D] [Group U]
    {X : Sites G P B} {I : Ideal R} {p w m : ℕ} {S : Finset P}
    {A : G →* GL ι (trunc I m)} {δ : G →* Rˣ} {ε : G →* E} {η : G →* U}

abbrev record (A : G →* GL ι (trunc I m)) (δ : G →* Rˣ) (ε : G →* E) :=
  (A.prod (δ.prod ε)).rangeRestrict

abbrev detPart (A : G →* GL ι (trunc I m)) (δ : G →* Rˣ) (ε : G →* E) :=
  (MonoidHom.fst _ _).comp (extraPart A δ ε)

abbrev widthPart (hw : w ≤ m) (A : G →* GL ι (trunc I m)) (η : G →* U) :=
  (MonoidHom.fst _ _).comp (widthReading hw A η).range.subtype

theorem finite_triples [Finite (trunc I m)] [Finite D] [Finite E]
    (A : G →* GL ι (trunc I m)) (d : D →* Rˣ) (δ₀ : G →* D) (ε : G →* E) :
    Finite (triples A (d.comp δ₀) ε) := by
  let J := (A.prod (δ₀.prod ε)).range
  let f : J → triples A (d.comp δ₀) ε := fun x =>
    ⟨(x.val.1,d x.val.2.1,x.val.2.2),by
      obtain ⟨g,hg⟩ := x.property
      rw [← hg]
      exact ⟨g,rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨_,g,rfl⟩
  exact ⟨(A.prod (δ₀.prod ε)).rangeRestrict g,rfl⟩

theorem record_lc [TopologicalSpace G] (hA : IsLocallyConstant A)
    (hd : IsLocallyConstant δ) (he : IsLocallyConstant ε) :
    IsLocallyConstant (record A δ ε) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(hA.prodMk (hd.prodMk he)).eventually_eq g] with y hy
  exact Subtype.ext hy

theorem record_sup (hA : X.Supported S A) (hd : X.Supported S δ) (he : X.Supported S ε) :
    X.Supported S (record A δ ε) :=
  fun b hb g hg => Subtype.ext <|
    Prod.ext (hA b hb g hg) (Prod.ext (hd b hb g hg) (he b hb g hg))

theorem record_det (hd : ∀ g, GeneralLinearGroup.det (A g) =
    Units.map (proj I m).toMonoidHom (δ g)) (ε : G →* E) (x : triples A δ ε) :
    GeneralLinearGroup.det (matrixPart A δ ε x) =
      Units.map (proj I m).toMonoidHom (detPart A δ ε x) := by
  obtain ⟨g,rfl⟩ := (A.prod (δ.prod ε)).rangeRestrict_surjective x
  exact hd g

theorem record_le (A : G →* GL ι (trunc I m)) (δ : G →* Rˣ) (hw : w ≤ m)
    (hε : ε.ker ≤ η.ker) : (record A δ ε).ker ≤ (widthMap hw A η).ker := by
  obtain ⟨f,hf⟩ := width_factor hw A δ hε
  intro g hg
  rw [← hf,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]

#print axioms finite_triples
#print axioms record_le
end NewProof.Temporary
end
