module

public import NewProof.InertiaLocal
public import NewProof.MixedLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Integral unramified diagonal changes

The free unramified quotient supplies finite cyclic powers of a prescribed
Frobenius. Uniqueness at every finite level makes these powers compatible,
and completeness realizes them by a single integral representation.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded Inertia Selmer
variable {R ι G P B H : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
    {I : Ideal R}

def Diag (Y : GL ι R) : Prop := ∃ d, Y.val = diagonal d

theorem diag_iff (Y : GL ι R) : Diag Y ↔ ∀ i j, i ≠ j → Y.val i j = 0 := by
  constructor
  · rintro ⟨d,hd⟩ i j h
    rw [hd,diagonal_apply_ne _ h]
  · intro h
    refine ⟨fun i => Y.val i i,?_⟩
    ext i j
    by_cases e : i = j
    · subst j; simp
    · rw [h i j e,diagonal_apply_ne _ e]

namespace Diag
variable {Y Z : GL ι R}

theorem mul (hy : Diag Y) (hz : Diag Z) : Diag (Y*Z) := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  exact ⟨_,by rw [Units.val_mul,hy,hz,diagonal_mul_diagonal]⟩

theorem commute (hy : Diag Y) (hz : Diag Z) : Commute Y Z := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  show Y * Z = Z * Y
  apply Units.ext
  simp only [Units.val_mul,hy,hz,diagonal_mul_diagonal,mul_comm]

theorem pow (hy : Diag Y) (n : ℕ) : Diag (Y^n) := by
  obtain ⟨d,hd⟩ := hy
  exact ⟨d^n,by rw [Units.val_pow_eq_pow_val,hd,diagonal_pow]⟩

theorem map {S : Type} [CommRing S] (hy : Diag Y) (f : R →+* S) :
    Diag (GeneralLinearGroup.map f Y) :=
  (diag_iff _).mpr fun i j e => by
    rw [GeneralLinearGroup.map_apply,(diag_iff _).mp hy i j e,map_zero]

end Diag

theorem cyclic_realization [Group H] [Finite H] (fr : UnramifiedFree X r) (h : H) :
    ∃ U : X.decomp r →* H, IsLocallyConstant U ∧
      (∀ x : X.decomp r, (x:G) ∈ X.inertia r → U x = 1) ∧
      U (Mixed.localFrob X r) = h ∧ ∀ x, ∃ n : ℕ, h^n = U x := by
  let Z := Subgroup.zpowers h
  obtain ⟨V,hc,hu,hf⟩ := fr.realize Z ⟨h,Subgroup.mem_zpowers h⟩
  refine ⟨Z.subtype.comp V,hc.comp Z.subtype,?_,congrArg Subtype.val hf,?_⟩
  · intro x hx
    rw [MonoidHom.comp_apply,hu _ hx,map_one]
  · intro x
    exact mem_powers_iff_mem_zpowers.mpr (V x).property

variable [IsAdicComplete I R] [∀ n, Finite (trunc I n)]

theorem unramified_diagonal (I : Ideal R) [IsAdicComplete I R] [∀ n, Finite (trunc I n)]
    (fr : UnramifiedFree X r) {F : GL ι R} (hf : Diag F) (hd : GeneralLinearGroup.det F = 1) :
    ∃ V : X.decomp r →* GL ι R,
      (∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (V x))) ∧
      (∀ x : X.decomp r, (x:G) ∈ X.inertia r → V x = 1) ∧
      V (Mixed.localFrob X r) = F ∧ (∀ x, GeneralLinearGroup.det (V x) = 1) ∧ ∀ x, Diag (V x) := by
  let q := fun m => GeneralLinearGroup.map (n:=ι) (proj I m)
  choose U hU using fun m => cyclic_realization fr (q m F)
  have hcomp {m n} (h : m ≤ n) (g) : GeneralLinearGroup.map (red I h) (U n g) = U m g := by
    let f := GeneralLinearGroup.map (n:=ι) (red I h)
    have e := fr.unique _ (f.comp (U n)) (U m) ((hU n).1.comp f) (hU m).1
      (fun x hx => by rw [MonoidHom.comp_apply,(hU n).2.1 _ hx,map_one]) (hU m).2.1
      (by change f (U n (Mixed.localFrob X r)) = U m (Mixed.localFrob X r)
          rw [(hU n).2.2.1,(hU m).2.2.1]; rfl)
    exact DFunLike.congr_fun e g
  let V := adicRepresentation I U hcomp
  have hs (m g) : q m (V g) = U m g := adicRepresentation_reduce I U hcomp g m
  refine ⟨V,?_,?_,Mixed.unit_ext I (fun m => (hs m _).trans (hU m).2.2.1),?_,?_⟩
  · intro n
    exact (funext (hs n)).symm ▸ (hU n).1
  · intro g hg
    exact Mixed.unit_ext I fun n => (hs n g).trans (((hU n).2.1 g hg).trans (map_one _).symm)
  · intro g
    apply adicRepresentation_det I U hcomp (1 : X.decomp r →* Rˣ)
    intro n
    obtain ⟨k,hk⟩ := (hU n).2.2.2 g
    rw [← hk,map_pow,GeneralLinearGroup.map_det,hd,map_one,one_pow]
    exact (map_one _).symm
  · intro g
    apply (diag_iff _).mpr
    intro i j hij
    apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
    intro n
    obtain ⟨k,hk⟩ := (hU n).2.2.2 g
    have h : Diag (q n (V g)) := by
      rw [hs,← hk]
      exact (hf.map _).pow k
    have e : proj I n ((V g).val i j) = proj I n 0 :=
      ((diag_iff _).mp h i j hij).trans (map_zero _).symm
    exact SModEq.sub_mem.mpr
      (by simpa only [smul_eq_mul,Ideal.mul_top] using Ideal.Quotient.eq.mp e)

#print axioms unramified_diagonal
end NewProof.Temporary
end
