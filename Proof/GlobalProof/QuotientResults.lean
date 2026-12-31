module

public import GlobalProof.Prop101
public import GlobalProof.Prolong

@[expose] public section


/-!
# The two ramification quantifiers in Propositions 9.4 and 10.1

At a finite height the support may depend on the height. The integral
representation descends once, before any of the reductions are taken.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Graded IsLocalRing
open scoped MatrixGroups
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type} [Field K] {M : Frame K} {S : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

theorem at_base {H : Type} [Group H] {A : Γ →* H} (ha : M.sites.Supported S A) :
    (Y).Supported S A :=
  fun v hv x hx => ha (base v,0) hv _ ⟨x,hx,rfl⟩

variable {p n w a₀ N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R] {π : R}
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ}
local notation "𝔪" => maximalIdeal R

theorem at_height_iff :
    AtHeight p M π ρ χ w a₀ N ↔
    ∃ (S : Finset (FinPrime K)) (P : (Y).group S →* GL (Fin n) (trunc 𝔪 N)),
      S.Nonempty ∧ M.sites.Supported S ρ ∧ M.sites.Supported S χ ∧
      IsLocallyConstant P ∧
      Approximation p M π ρ χ.range.subtype χ.rangeRestrict w a₀ S (P.comp ((Y).proj S)) := by
  constructor
  · rintro ⟨S,P,A⟩
    have supp := at_base A.sp
    have sp : M.sites.Supported S ρ := by
      intro b hb g hg
      rw [← A.red,A.sp _ hb _ hg,map_one]
      rfl
    have sd : M.sites.Supported S χ := fun b hb g hg =>
      congrArg Subtype.val (A.sd b hb g hg)
    exact ⟨S,(Y).descend S P (A.lc.isClosed_fiber 1) supp,A.req,sp,sd,
      (Y).descend_lc S P A.lc supp,A⟩
  · rintro ⟨S,P,_,_,_,_,A⟩
    exact ⟨S,_,A⟩

variable [T2Space R]
theorem fixed_lift_iff :
    FixedLift M ρ χ ↔
    ∃ (S : Finset (FinPrime K)) (U : (Y).group S →* GL (Fin n) R),
      S.Nonempty ∧ M.sites.Supported S ρ ∧ M.sites.Supported S χ ∧ Continuous U ∧
      (∀ g, GeneralLinearGroup.det (U ((Y).proj S g)) = χ g) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U ((Y).proj S g)) = ρ g) := by
  constructor
  · rintro ⟨S,U,hn,cu,hu,det,red⟩
    have hs := at_base hu
    have closed : IsClosed (U.ker : Set Γ) := isClosed_eq cu continuous_const
    have sp : M.sites.Supported S ρ := by
      intro b hb g hg
      rw [← red,hu _ hb _ hg,map_one]
    have sd : M.sites.Supported S χ := by
      intro b hb g hg
      rw [← det,hu _ hb _ hg,map_one]
    exact ⟨S,(Y).descend S U closed hs,hn,sp,sd,(Y).descend_cont S U closed cu hs,det,red⟩
  · rintro ⟨S,U,hn,_,_,cu,det,red⟩
    refine ⟨S,U.comp ((Y).proj S),hn,cu.comp ((Y).quotient S).continuous,?_,det,red⟩
    apply M.site_support (transitive K)
    intro v hv x hx
    rw [MonoidHom.comp_apply,(Y).kill S v hv x hx,map_one]

#print axioms at_height_iff
#print axioms fixed_lift_iff
end GlobalProof.FF
end
