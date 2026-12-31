module

public import Unconditional.BrauerPairZero

@[expose] public section


/-! Changing a prolongation changes the root sequence by the inverse
automorphism. This identity holds on all scalar cochains. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer NewProof.Selmer.Standard GroundTheory.ProfCoh
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 8100
set_option synthInstance.maxHeartbeats 98000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "Γ" => Gal(AlgebraicClosure K/K)

def translatedRoots (f : Γ) : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p where
  val j := f⁻¹ (r.val j)
  primitive j := (r.primitive j).map_of_injective (f⁻¹).injective
  step j := by rw [← map_pow,r.step]

theorem translated_read (f : Γ) (x : RationalCircle) :
    (translatedRoots r f).read x = f⁻¹ (r.read x) := by
  unfold NewProof.Selmer.Number.RootSequence.read rootCoordinate
  split
  · rw [map_pow]; rfl
  · rw [map_one]

theorem translated_trace (a : Point K) (f : Γ) (z : D a → D a → RationalCircle) :
    Normalize.trace L (translatedRoots r f) (invariants L) a 1 z =
    Normalize.trace L r (invariants L) a f z := by
  unfold Normalize.trace Normalize.traceAt
  apply congrArg (invariants L a)
  apply congrArg (Normalize.brauerRead (L a).F (L a).E)
  funext g h
  let C := (L a).comparison
  let x := z (C.e g) (C.e h)
  classical
  let d (y : AlgebraicClosure K) : (L a).Eˣ :=
    if e : ∃ w : (L a).Eˣ, C.j w.val = C.B y then e.choose else 1
  change d ((1 : Γ)⁻¹ ((translatedRoots r f).read x)) = d (f⁻¹ (r.read x))
  rw [translated_read,inv_one]
  rfl

theorem bijective_transfer {A B X Y : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup X] [AddCommGroup Y] (t : A →+ B →+ QZ) (ht : Function.Bijective t)
    (u : X ≃+ A) (v : Y ≃+ B) (f : X →+ Y →+ RationalCircle)
    (he : ∀ x y, f x y = QZ.toAddCircle (t (u x) (v y))) : Function.Bijective f := by
  constructor
  · intro x x' h
    apply u.injective
    apply ht.1
    apply AddMonoidHom.ext
    intro b
    obtain ⟨y,rfl⟩ := v.surjective b
    apply QZ.toAddCircle.injective
    rw [← he,← he,h]
  · intro z
    let w := QZ.toAddCircle.symm.toAddMonoidHom.comp (z.comp v.symm.toAddMonoidHom)
    obtain ⟨a,ha⟩ := ht.2 w
    refine ⟨u.symm a,AddMonoidHom.ext fun y => ?_⟩
    rw [he,u.apply_symm_apply,ha]
    change QZ.toAddCircle (QZ.toAddCircle.symm (z (v.symm (v y)))) = _
    rw [v.symm_apply_apply,QZ.toAddCircle.apply_symm_apply]

#print axioms translated_trace
#print axioms bijective_transfer
end GlobalProof.FF.Brauer
end
