module

public import NewProof.FramedLargeOrder
public import NewProof.FramedWittMap
public import NewProof.FramedTeich
public import NewProof.FramedApplyBIP

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Choosing the coefficient enlargement

The only group-theoretic input in this choice is the finite splitting
field theorem for finite-image representations over a finite field.
It is imposed on residual representations only.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing
open scoped Padic

/-- Finite splitting field theorem in the form needed for a finite
image, including persistence over a larger finite field. -/
def FiniteSplitting : Prop :=
  ∀ (k G n : Type) [Field k] [Finite k] [Group G] [Fintype n] [DecidableEq n]
    (β : G →* GL n k), Finite β.range →
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (i : k →+* L),
      ∀ (D : Type) [Field D] [Finite D] (j : L →+* D),
        AbsolutelySimpleFactors (transportRep (j.comp i) β)

variable {p : ℕ} [Fact p.Prime] {F k n : Type} [Field F] [Algebra ℚ_[p] F]
    [Module.Finite ℚ_[p] F] [Field k] [Finite k] [CharP k p]
    [Fintype n] [DecidableEq n] [TopologicalSpace (WittVector p k)]
    [IsTopologicalRing (WittVector p k)]

local notation "W" => WittVector p k

structure Enlargement (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F]
    {k : Type} [Field k] [TopologicalSpace (WittVector p k)]
    (β : LocalGalois F →* GL n k) where
  S : Type
  [ring : CommRing S]
  [dom : IsDomain S]
  [dvr : IsDiscreteValuationRing S]
  [coeff : Algebra (WittVector p k) S]
  [fin : Module.Finite (WittVector p k) S]
  [free : Module.Free (WittVector p k) S]
  [loc : IsLocalHom (algebraMap (WittVector p k) S)]
  [top : UniformSpace S]
  [add : IsUniformAddGroup S]
  [tring : IsTopologicalRing S]
  [cpt : CompactSpace S]
  [t2 : T2Space S]
  [finD : Finite (ResidueField S)]
  [charD : CharP (ResidueField S) p]
  [emb : Algebra k (ResidueField S)]
  field : CoefficientField p F S
  continuous : Continuous (algebraMap (WittVector p k) S)
  res : (residue S).comp (algebraMap (WittVector p k) S) =
    (algebraMap k (ResidueField S)).comp WittVector.constantCoeff
  split : AbsolutelySimpleFactors (transportRep (algebraMap k (ResidueField S)) β)

attribute [instance] Enlargement.ring Enlargement.dom Enlargement.dvr Enlargement.coeff
  Enlargement.fin Enlargement.free Enlargement.loc Enlargement.top Enlargement.add
  Enlargement.tring Enlargement.cpt Enlargement.t2 Enlargement.finD Enlargement.charD Enlargement.emb

theorem choose_enlargement (splitting : FiniteSplitting)
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) (β : LocalGalois F →* GL n k) :
    Nonempty (Enlargement p F β) := by
  let : Finite (GL n k) := Finite.of_injective
    (fun M : GL n k => (M : Matrix n n k)) Units.val_injective
  obtain ⟨L,fL,finL,i,hL⟩ := splitting k (LocalGalois F) n β inferInstance
  let : CharP L p := charP_of_injective_ringHom i.injective p
  obtain ⟨S,hS,hd,hdvr,fd,cd,alg,j,cf,complete,fin,inj,hr⟩ := large_order p F L
  let : IsAdicComplete (maximalIdeal S) S := complete
  let : Module.Finite (WittVector p (ResidueField S)) S := fin
  obtain ⟨top,add,tr,cpt,t2,had⟩ := compact_coefficient S
  obtain ⟨a,finite,free,loc,res⟩ := finite_free_map p S inj hr (j.comp i)
  let : Algebra W S := a
  let : IsLocalHom (algebraMap W S) := loc
  have hw : IsAdic (maximalIdeal W) := by
    rw [(WittVector.irreducible (k := k) p).maximalIdeal_eq]
    exact hW
  let : Algebra k (ResidueField S) := (j.comp i).toAlgebra
  let : Module.Finite W S := finite
  let : Module.Free W S := free
  exact ⟨⟨S,cf,local_continuous (algebraMap W S) hw had,res,hL _ j⟩⟩

#print axioms choose_enlargement
end NewProof.Framed
