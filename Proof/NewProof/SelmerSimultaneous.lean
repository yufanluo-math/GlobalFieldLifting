module

public import NewProof.SelmerFrame
public import NewProof.SelmerArithmetic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Simultaneous readings on the actual adjoint and dual lattices

The prime lemma here accepts classes, not chosen cocycles. It uses
the compact bound and the frame theorem at a width fixed before
the two classes or their support are chosen.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers
open LiftingAudit.SelmerRootDepthWitness IsDiscreteValuationRing IsLocalRing

variable {R n Γ J G : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [Group Γ] [Group J] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {π : R} {W b B e : ℕ} {r : Γ →* J} {q : G →* J}
  {i c : n}

abbrev TLayer (n R : Type) [Fintype n] [CommRing R] (π : R) (j : ℕ) :=
  PowerLayer (V := principalTraceZero n R) π j
abbrev DLayer (n R : Type) [Fintype n] [CommRing R] (π : R) (j : ℕ) :=
  PowerLayer (V := DualLattice n R) π j

abbrev alpha (π : R) (W : ℕ) (i c : n) (g : SpecialLinearGroup n R) :
    TLayer n R π W →ₗ[R] Coeff π W :=
  scalarEval π W (primalFrameEvaluation i c g)

abbrev beta (π : R) (W : ℕ) (hic : i ≠ c) (g : SpecialLinearGroup n R) :
    DLayer n R π W →ₗ[R] Coeff π W :=
  scalarEval π W (dualFrameEvaluation (LinearEquiv.refl R (DualLattice n R)) hic g)

/-- The quantifiers make the frame loss independent of width,
support and the witnesses. -/
def FrameBound (π : R) (hic : i ≠ c) (B : ℕ) : Prop :=
  ∀ (b W : ℕ) (high : b+B+1 ≤ W) (x : TLayer n R π W) (y : DLayer n R π W),
    layerReduction π (show b+1 ≤ W by omega) x ≠ 0 →
    layerReduction π (show b+1 ≤ W by omega) y ≠ 0 →
    ∃ g : SpecialLinearGroup n R, trunc π high (alpha π W i c g x) ≠ 0 ∧
      trunc π high (beta π W hic g y) ≠ 0

variable [IsDomain R]

theorem frame_bound [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [CompactSpace R] (hic : i ≠ c) (hπ : π ≠ 0)
    (ha : IsAdic (Ideal.span {π} : Ideal R)) : ∃ B, FrameBound π hic B := by
  obtain ⟨_,B,h⟩ := quotient_frames hic hπ ha (LinearEquiv.refl R (DualLattice n R))
  refine ⟨B,?_⟩
  intro b W high x y hx hy
  obtain ⟨g,_,h₁,h₂⟩ := h b W high x y hx hy
  exact ⟨g,h₁,h₂⟩

namespace Shared
variable {ρ σ : Γ →* GL (Diagonal.Idx i) R} (M : Shared r ρ π W) (N : Shared r σ π W)

abbrev adjoint (hq : IsLocallyConstant (q : G → J)) (j : ℕ) :=
  M.coeff (integralTraceZeroCoordinateEquiv i) hq j

abbrev cartier (hq : IsLocallyConstant (q : G → J)) (j : ℕ) :=
  M.coeff (dualEquiv i).symm hq j

variable [IsDiscreteValuationRing R] [Finite (Coeff π W)] [Finite J]

theorem simultaneous {Place : Type} (hic : i ≠ c)
    (hπ : Irreducible π) {p : ℕ} [CharP (ResidueField R) p]
    (hp : p.Prime) (he : addVal R (p : R) = e) (high : b+B+e+1 ≤ W)
    (actBound : CompactBound ρ π b) (dualBound : CompactBound σ π b)
    (frames : FrameBound π hic B) (S : Finset Place) (Frob : Place → G → Prop)
    (cheb : ∀ (H : Type) [Group H] [Finite H] (h : G →* H),
      IsLocallyConstant (h : G → H) → ∀ g, ∃ v ∉ S, ∃ φ, Frob v φ ∧ h φ = h g)
    (hq : IsLocallyConstant (q : G → J)) (sq : Function.Surjective q)
    (A : Submodule R (M.adjoint hq W).H1) (D : Submodule R (N.cartier hq W).H1)
    (x : (M.adjoint hq W).H1) (hx : x ∈ A) (live : π ^ (W-1) • x ≠ 0)
    (y : (N.cartier hq W).H1) (hy : y ∈ D) (live' : π ^ (W-1) • y ≠ 0)
    (target : SpecialLinearGroup n R → J)
    (act : ∀ g, M.matrix W (target g) = 1)
    (act' : ∀ g, N.matrix W (target g) = 1) :
    ∃ g, ∃ v ∉ S, ∃ φ, Frob v φ ∧ q φ = target g ∧
      ∃ (triv : ∀ x, (M.adjoint hq W).act φ x = x)
        (triv' : ∀ y, (N.cartier hq W).act φ y = y),
      ∃ u ≤ b+B+e, ∃ w ≤ b+B+e,
        A.map ((alpha π W i c g).comp ((M.adjoint hq W).eval φ triv)) = layer π u ⊤ ∧
        D.map ((beta π W hic g).comp ((N.cartier hq W).eval φ triv')) = layer π w ⊤ := by
  let tc := integralTraceZeroCoordinateEquiv (R := R) i
  let dc := (dualEquiv (R := R) i).symm
  have : Finite (TLayer n R π W) := Finite.of_equiv _ (latticeEquiv tc π W).symm.toEquiv
  have : Finite (DLayer n R π W) := Finite.of_equiv _ (latticeEquiv dc π W).symm.toEquiv
  obtain ⟨f,rfl⟩ := (M.adjoint hq W).d.range.mkQ_surjective x
  obtain ⟨d,rfl⟩ := (N.cartier hq W).d.range.mkQ_surjective y
  let F : Crossed R q (TLayer n R π W) := ⟨M.act tc W, f.val,f.property.1,f.property.2⟩
  let H : Crossed R q (DLayer n R π W) := ⟨N.act dc W, d.val,d.property.1,d.property.2⟩
  exact prime_ideals hπ hp he high S Frob cheb hq sq M.lc M.onto F H A D hx hy live live'
    (M.detection tc actBound (by omega)) (N.detection dc dualBound (by omega))
    (alpha π W i c) (beta π W hic) (frames b W (by omega)) target
    (fun g => M.trivial tc _ (act g)) (fun g => N.trivial dc _ (act' g))

#print axioms simultaneous
end Shared
#print axioms frame_bound
end NewProof.Selmer
