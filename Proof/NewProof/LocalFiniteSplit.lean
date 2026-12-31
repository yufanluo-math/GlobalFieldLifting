module

public import NewProof.LocalSchurTransport
public import NewProof.LocalAway

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single finite residue extension splits the entire prime-to-p
inertia image. The scalar commutant conclusion holds for every further
finite field and every embedding of the selected extension into it. -/
noncomputable section
namespace NewProof.Local
open Matrix Orbit LiftingCharZero.CHT
variable {G k ι : Type} [Group G] [Field k] [Finite k] [Fintype ι] [DecidableEq ι]
  {p : ℕ} [CharP k p] {P : Subgroup G} {A : G →* GL ι k}

theorem finite_split (hp : ¬ p ∣ Nat.card (A.comp P.subtype).range) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)) (_ : Finite E)
      (n : ℕ) (d : Fin n → ℕ) (e : ι ≃ (Σ j, Fin (d j))),
      ∀ (K : Type) [Field K] [Finite K] [CharP K p] (f : E →+* K),
        OriginalInertiaHasScalarConstituents433 P (matrixGroupLinearHom.comp
          ((reindexMatrixGL e).comp
            ((GeneralLinearGroup.map (f.comp (algebraMap k E))).comp A))) := by
  let r := A.comp P.subtype
  let Γ := r.range
  let : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨n,d,e,B,τ,hs,hn,hr⟩ :=
    inertia_matrix_blocks_over_extension (K:=AlgebraicClosure k) p Γ.subtype hp
  obtain ⟨E,hE,B₀,τ₀,_,hτ,hB⟩ := finite_residual_block_descent (fun j => Fin (d j))
    ((reindexMatrixGL e).comp Γ.subtype) B τ hr
  refine ⟨E,hE,n,d,e,?_⟩
  intro K _ _ _ f
  let : NeZero (Nat.card Γ : K) := ⟨fun h => hp ((CharP.cast_eq_zero_iff K p _).mp h)⟩
  let v := f.comp (algebraMap k E)
  let U := (reindexMatrixGL e).comp ((GeneralLinearGroup.map v).comp A)
  let C := GeneralLinearGroup.map f B₀
  let W := fun j => (GeneralLinearGroup.map f).comp (τ₀ j)
  have he (x : P) : U x.val * C =
      C * dependentBlockDiagonalGL (fun j => Fin (d j)) (fun j => W j (r.rangeRestrict x)) := by
    have h := congrArg (GeneralLinearGroup.map f) (hB (r.rangeRestrict x))
    rw [map_mul,map_mul,dependentBlockDiagonalGL_red] at h
    change reindexMatrixGL e (GeneralLinearGroup.map v (A x.val)) * _ = _
    rw [← reindexMatrixGL_map]
    exact h
  have hw (j) : Schur (W j) := by
    let : Nonempty (Fin (d j)) := hn j
    apply schur_over_finite f E.subtype (τ₀ j)
    rw [hτ j]
    exact hs j
  exact scalarConstituentsOnOriginalInertiaFromItsFiniteSplitImage433
    (fun j => Fin (d j)) P U r.rangeRestrict r.rangeRestrict_surjective C W he
    (fun j => by let : Nonempty (Fin (d j)) := hn j; exact (hw j).simple) (fun j => (hw j).linear)

end NewProof.Local
