module

public import ActualFlatPowerSeriesPresentation433
public import RegularPresentationDimension433
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The commutative algebra inputs to the framed argument

The complete intersection condition on the special fibre is expressed
using *some* regular presentation. Presentation independence in a regular
local ring (the case of Matsumura, Theorem 21.2(ii), used here) is an
explicit proposition to be supplied by the caller. No regularity hypothesis
is imposed on the chosen matrix presentation.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing RingTheory.Sequence LiftingCharZero.PadicFixedDeterminant

def CompleteIntersection (L A : Type) [Field L] [CommRing A] : Prop :=
  ∃ (a b : ℕ) (u : Fin b → MvPowerSeries (Fin a) L),
    IsRegular (MvPowerSeries (Fin a) L) (List.ofFn u) ∧
    Nonempty ((MvPowerSeries (Fin a) L ⧸ Ideal.span (Set.range u)) ≃+* A)

def Matsumura212 : Prop :=
  ∀ (L σ : Type) [Field L] [Finite L] [Finite σ] (P : Ideal (MvPowerSeries σ L)),
    P.IsPrime → CompleteIntersection L (MvPowerSeries σ L ⧸ P) →
    ∃ (b : ℕ) (u : Fin b → MvPowerSeries σ L),
      P = Ideal.span (Set.range u) ∧ IsRegular (MvPowerSeries σ L) (List.ofFn u)

abbrev special {S : Type} [CommRing S] (B : Type) [CommRing B] [Algebra S B] (t : S) :=
  B ⧸ Ideal.span ({algebraMap S B t} : Set B)

/-- Only these consequences of BIP are used. In particular no power
series variables, Jacobian minor or arc are specified by this input. -/
def FibreGeometry {S : Type} [CommRing S] (L B : Type) [Field L] [CommRing B] [Algebra S B]
    (t : S) (d : ℕ) : Prop :=
  Module.Flat S B ∧ IsDomain (special B t) ∧
  ringKrullDim (special B t) = (d : ℕ) ∧ CompleteIntersection L (special B t)

variable {S L B σ : Type} [CommRing S] [Field L] [CommRing B] [Algebra S B]
  {t : S} {r : S →+* L}

theorem special_presentation (hs : Function.Surjective r) (ht : RingHom.ker r = Ideal.span {t})
    {f : MvPowerSeries σ S →ₐ[S] B} (hf : Function.Surjective f) :
    ∃ g : MvPowerSeries σ L →+* special B t, Function.Surjective g ∧
      (RingHom.ker f).map (MvPowerSeries.map r) = RingHom.ker g ∧
      (Ideal.Quotient.mk _).comp f.toRingHom = g.comp (MvPowerSeries.map r) := by
  let h := MvPowerSeries.map (σ := σ) r
  let q := Ideal.Quotient.mk (Ideal.span ({algebraMap S B t} : Set B))
  have hred : Function.Surjective h := powerSeries_map_surjective r hs
  have hk : RingHom.ker h = Ideal.span {C t} := ker_map_powerSeries_of_principal_ker r t ht
  have hv : RingHom.ker q = Ideal.span {f (C t)} := by
    rw [Ideal.mk_ker,show f (C t) = _ from f.commutes t]
  have hz : RingHom.ker h ≤ RingHom.ker (q.comp f.toRingHom) := by
    rw [hk,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    change q (f (C t)) = 0
    rw [← RingHom.mem_ker,hv]
    exact Ideal.mem_span_singleton_self _
  let g := h.liftOfSurjective hred ⟨q.comp f.toRingHom,hz⟩
  have hg : q.comp f.toRingHom = g.comp h :=
    (RingHom.liftOfSurjective_comp h hred ⟨q.comp f.toRingHom,hz⟩).symm
  have hsur : Function.Surjective (g.comp h) := by
    rw [← hg]
    exact Ideal.Quotient.mk_surjective.comp hf
  have h0 : h (C t) = 0 :=
    RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self (C t))
  exact ⟨g,Function.Surjective.of_comp hsur,
    map_ker_eq_ker_special_fibre f.toRingHom hf h hred q g hg (C t) hv h0,hg⟩

theorem regular_presentation (mats : Matsumura212) [Finite L] [Fintype σ] {d : ℕ}
    (hs : Function.Surjective r) (ht : RingHom.ker r = Ideal.span {t})
    {f : MvPowerSeries σ S →ₐ[S] B} (hf : Function.Surjective f)
    (geom : FibreGeometry L B t d) :
    ∃ (b : ℕ) (u : Fin b → MvPowerSeries σ L),
      (RingHom.ker f).map (MvPowerSeries.map r) = Ideal.span (Set.range u) ∧
      (Ideal.span (Set.range u)).IsPrime ∧
      IsRegular (MvPowerSeries σ L) (List.ofFn u) ∧ Fintype.card σ = d + b := by
  obtain ⟨g,hsur,hker,_⟩ := special_presentation hs ht hf
  obtain ⟨_,hdom,hd,a,c,v,hreg,⟨ev⟩⟩ := geom
  let e := g.quotientKerEquivOfSurjective hsur
  have hp : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  obtain ⟨b,u,hu,hur⟩ := mats L σ (RingHom.ker g) hp ⟨a,c,v,hreg,⟨ev.trans e.symm⟩⟩
  refine ⟨b,u,hker.trans hu,hu ▸ hp,hur,?_⟩
  have hlist : Ideal.ofList (List.ofFn u) = RingHom.ker g :=
    (congrArg Ideal.span (Set.ext fun x => List.mem_ofFn' u x)).trans hu.symm
  have eq := ringKrullDim_specialFibre_add_relations (List.ofFn u) hur
  rw [hlist,ringKrullDim_eq_of_ringEquiv e,hd,List.length_ofFn,Nat.card_eq_fintype_card] at eq
  exact_mod_cast eq.symm

#print axioms regular_presentation
end NewProof.Framed
