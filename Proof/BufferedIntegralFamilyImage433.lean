module

public import PrincipalIntegralMatrixDepth433
public import TraceZeroKernelProjection
public import MarkedBufferedTower

@[expose] public section


/-! Pass the actual integral families of §8 to the finite marking sets
in the buffered obstruction criterion, preserving the same witness. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option hygiene false
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {O I L : Type} [CommRing O] [Fintype I] [DecidableEq I] [Group L]
  (π : O) (family : Set (L →* GL I O))

def bufferedIntegralFamilyImage433 (m : ℕ) : Set (L →* GL I (PrincipalAdicQuotient π m)) :=
  (fun σ => (principalIntegralMatrixLevel433 π m).comp σ) '' family

def bufferedIntegralRealizes433 (a r : ℕ) (le : r≤a)
    (Z : Set (L → principalTraceZero I (PrincipalAdicQuotient π r))) : Prop :=
  ∀ σ ∈ family, ∀ z ∈ Z, ∃ τ ∈ family, ∀ g,
    principalTraceZeroExp π a r le (Multiplicative.ofAdd (z g))*principalIntegralMatrixLevel433 π (a+r) (σ g)=
      principalIntegralMatrixLevel433 π (a+r) (τ g)

theorem bufferedFiniteMarkingRealizes433 {a r : ℕ} {le : r≤a}
    {Z : Set (L → principalTraceZero I (PrincipalAdicQuotient π r))}
    (actual : bufferedIntegralRealizes433 π family a r le Z)
    {σ : L →* GL I (PrincipalAdicQuotient π (a+r))} (member : σ∈bufferedIntegralFamilyImage433 π family (a+r))
    {z} (hz : z∈Z) : ∃ τ∈bufferedIntegralFamilyImage433 π family (a+r), ∀ g,
      τ g=principalTraceZeroExp π a r le (Multiplicative.ofAdd (z g))*σ g := by
  obtain ⟨σ,hσ,rfl⟩ := member
  obtain ⟨τ,hτ,h⟩ := actual σ hσ z hz
  exact ⟨_,⟨τ,hτ,rfl⟩,fun g => (h g).symm⟩

#print axioms bufferedFiniteMarkingRealizes433

variable {G U ι κ : Type} [Group G] [TopologicalSpace G] {H : U → Type} [∀ u, Group (H u)]
  (loc : ∀ u, H u →* G) (integral : ∀ u, Set (H u →* GL I O))
  (δ : G →* Oˣ) (fin : ι → U) (real : κ → U)

theorem bufferedAssembleFiniteAndReal433 (cover : ∀ u, (∃ v, fin v=u) ∨ (∃ w, real w=u))
    {m : ℕ} (Q : G →* GL I (PrincipalAdicQuotient π m)) (lc : IsLocallyConstant Q)
    (det : ∀ g, GeneralLinearGroup.det (Q g)=Units.map (principalAdicMk π m) (δ g))
    (hf : ∀ v, Q.comp (loc (fin v))∈bufferedIntegralFamilyImage433 π (integral (fin v)) m)
    (hr : ∀ w, Q.comp (loc (real w))∈bufferedIntegralFamilyImage433 π (integral (real w)) m) :
    isMarkedBufferedLayer (principalAdicIdeal π) loc integral δ m Q := by
  refine ⟨lc,det,fun u => ?_⟩
  have h : Q.comp (loc u)∈bufferedIntegralFamilyImage433 π (integral u) m := by
    rcases cover u with ⟨v,rfl⟩ | ⟨w,rfl⟩
    · exact hf v
    · exact hr w
  obtain ⟨σ,member,hσ⟩ := h
  exact ⟨σ,member,fun x => (DFunLike.congr_fun hσ x).symm⟩

#print axioms bufferedAssembleFiniteAndReal433
end LiftingAudit
end
