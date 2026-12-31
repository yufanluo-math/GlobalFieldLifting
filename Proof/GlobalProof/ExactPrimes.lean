module

public import GlobalProof.UniformQuotient
public import GlobalProof.LocalClosureActual
public import GlobalProof.FrobFamilyBounds
public import NewProof.PreciseLocal

@[expose] public section


/-!
# The finite approximations over the completions of a function field

Only the maximal extension unramified outside S and the actual local
absolute groups occur in the statement. The condition at v is imposed
for every prolongation of v. A change of prolongation requires lifting
a conjugating matrix from the finite quotient.

The bound 2(s + cₙ) + w is imposed before the height. Enlarging a depth
preserves every lattice and every member of a family.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix IsLocalRing NewProof NewProof.Graded NewProof.Local NewProof.Mixed
open NewProof.Number (Norm)
open LiftingAudit
open scoped MatrixGroups Padic Classical
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000
variable {K : Type} [Field K] {M : Frame K} {S : Finset (FinPrime K)}
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
variable {p n w a N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R] {π : R}
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R

/-- The rank is n² − 1 at every prime. The determinant identity holds
on the entire family. -/
def FamilyAtCompletion (π : R) (χ : Γ →* Rˣ) (w a : ℕ)
    (P : Γ →* GL (Fin n) (trunc 𝔪 N)) (u : Point K) (C : LocalModel u) : Prop :=
  let c := C.comparison.e
  ∃ (σ : Gal(C.E/C.F) →* GL (Fin n) R)
    (B : Family π w a (n^2-1) σ),
    Continuous σ ∧
    (∀ g, GeneralLinearGroup.map (proj 𝔪 N) (σ g) = P (c g).val) ∧
    ∀ τ ∈ B.members, ∀ g, GeneralLinearGroup.det (τ g) = χ (c g).val

def AtCompletions (p : ℕ) [Fact p.Prime] (π : R)
    (ρ : Γ →* GL (Fin n) κ) (χ : Γ →* Rˣ) (w a N : ℕ) : Prop :=
  ∃ (S : Finset (FinPrime K)) (P : (Y).group S →* GL (Fin n) (trunc 𝔪 N)) (hN : 1 ≤ N),
    let A := P.comp ((Y).proj S)
    S.Nonempty ∧ (∀ v ∉ S, GlobalProof.Unramified ρ v) ∧
    (∀ v ∉ S, GlobalProof.Unramified χ v) ∧ IsLocallyConstant P ∧
    (∀ g, GeneralLinearGroup.map (res 𝔪 hN) (A g) = ρ g) ∧
    (∀ g, GeneralLinearGroup.det (A g) = Units.map (proj 𝔪 N).toMonoidHom (χ g)) ∧
    (ρ.ker ⊓ χ.ker ⊓ (cyclotomic K (AlgebraicClosure K) p).ker).map A =
      gamma (layerIdeal 𝔪 N) 1 ∧
    ∀ u : Point K, u.v ∈ S → FamilyAtCompletion π χ w a A u (actualModel F u)

structure ApproximationsAtCompletions (p : ℕ) [Fact p.Prime] (π : R)
    (ρ : Γ →* GL (Fin n) κ) (χ : Γ →* Rˣ) : Prop where
  residual : IsLocallyConstant ρ
  continuous : IsLocallyConstant χ
  finite : Finite χ.range
  det : ∀ g, Units.map (residue R).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ g)
  lifts : ∀ w : ℕ, 1 ≤ w → ∀ s e : ℕ, ∀ Q : ℤ_[p]ˣ, e ∣ s →
    Norm ρ χ Q s e → w + e ≤ s →
    ∃ a₀, max w (2 * (s + TameBounds.maxGap R n) + w) ≤ a₀ ∧
      ∃ N₀, ∀ N ≥ N₀, AtCompletions F p π ρ χ w a₀ N

variable {P : Gal(AlgebraicClosure K/K) →* GL (Fin n) (trunc (maximalIdeal R) N)}

section
variable [IsTopologicalRing R]

theorem Approximation.at_completion
    (H : Approximation p M π ρ χ.range.subtype χ.rangeRestrict w a S P)
    (hp : Irreducible π) (u : Point K) (hv : u.v ∈ S) (C : LocalModel u) :
    FamilyAtCompletion π χ w a P u C := by
  have hx := Approximation.charts (R := R) (ι := Fin n) (D := χ.range) (M := M) H u.v hv
  obtain ⟨b,hb,U,hU,d,hd,⟨B⟩⟩ := hx
  rw [Fintype.card_fin] at B
  let c := C.comparison
  obtain ⟨g,hg⟩ := transitive K u b.1 hb.symm
  let f : Gal(C.E/C.F) →* M.sites.decomp b :=
    (GlobalProof.FF.conj hg).comp c.e.toMonoidHom
  have sur : Function.Surjective f := (conj_surj hg).comp c.e.surjective
  have cf : Continuous f := (conj_cont hg).comp c.he
  have eq (x : Gal(C.E/C.F)) :
      (f x).val = g * (c.e x).val * g⁻¹ := rfl
  obtain ⟨V,hV⟩ := Bootstrap.Parameters.lift_matrix H.pos (P g)
  let σ := NewProof.Local.Frame.representation V⁻¹ (U.comp f)
  let T := (((B.atDepth hd).pull f sur cf hp.ne_zero).conjugate V⁻¹)
  unfold FamilyAtCompletion
  refine ⟨σ,T,T.continuous _ T.center,?_,?_⟩
  · intro x
    change GeneralLinearGroup.map (proj 𝔪 N) (V⁻¹ * U (f x) * (V⁻¹)⁻¹) = P (c.e x).val
    rw [map_mul,map_mul,inv_inv,map_inv,hV,(hU.1 _).1,eq,map_mul,map_mul,map_inv]
    group
  · intro τ hτ x
    rw [T.det τ hτ x]
    change GeneralLinearGroup.det (V⁻¹ * U (f x) * (V⁻¹)⁻¹) = χ (c.e x).val
    have hd' : GeneralLinearGroup.det (U (f x)) = χ (f x).val := (hU.1 _).2
    rw [map_mul,map_mul,map_inv,inv_inv,hd',eq,map_mul,map_mul,map_inv,
      mul_comm (χ g),mul_inv_cancel_right,mul_comm (GeneralLinearGroup.det V)⁻¹,
      mul_assoc,inv_mul_cancel,mul_one]

theorem HeightOnQuotient.at_completions
    (H : HeightOnQuotient p M π ρ χ w a N) (hp : Irreducible π) :
    AtCompletions F p π ρ χ w a N := by
  obtain ⟨S,P,hn,hr,hc,hP,A⟩ := H
  exact ⟨S,P,A.pos,hn,M.support_iff.mp hr,M.support_iff.mp hc,hP,A.red,A.det,A.full,
    fun u hv => Approximation.at_completion (χ := χ) A hp u hv (actualModel F u)⟩
end

theorem AtCompletions.raise_depth {a' : ℕ} (H : AtCompletions F p π ρ χ w a N)
    (ha : a ≤ a') : AtCompletions F p π ρ χ w a' N := by
  obtain ⟨S,P,hN,hn,hr,hc,hP,red,det,full,fam⟩ := H
  refine ⟨S,P,hN,hn,hr,hc,hP,red,det,full,?_⟩
  intro u hu
  obtain ⟨σ,B,c,r,t⟩ := fam u hu
  exact ⟨σ,B.atDepth ha,c,r,t⟩

theorem FamilyAtCompletion.chart (M : Frame K) (u : Point K) {C : LocalModel u}
    (H : FamilyAtCompletion π χ w a P u C)
    (hp : Irreducible π) (hi : IsAdic 𝔪) :
    ∃ b, M.sites.prime b = u.v ∧
      ∃ U : M.sites.decomp b →* GL (Fin n) R,
        LocalLift (M.sites.decomp b) P χ U ∧ ∃ d ≤ a,
        Nonempty (Family π w d (Fintype.card (Fin n) ^ 2 - 1) U) := by
  obtain ⟨σ,B,hc,hr,hd⟩ := H
  let c := C.comparison
  let f : D u →* Gal(C.E/C.F) := c.e.symm.toMonoidHom
  have cf : Continuous f := c.continuous_symm
  have eq (g : D u) : c.e (f g) = g := c.e.apply_symm_apply g
  refine ⟨(u,0),rfl,σ.comp f,⟨?_,?_⟩,a,le_rfl,?_⟩
  · intro g
    have h1 : GeneralLinearGroup.map (proj 𝔪 N) (σ (f g)) = P (c.e (f g)).val := hr _
    have h2 : GeneralLinearGroup.det (σ (f g)) = χ (c.e (f g)).val := hd σ B.center _
    exact ⟨h1.trans (congrArg (fun z : D u => P z.val) (eq g)),
      h2.trans (congrArg (fun z : D u => χ z.val) (eq g))⟩
  · intro r
    have he : 𝔪 = principalAdicIdeal π := hp.maximalIdeal_eq
    rw [he] at hi ⊢
    exact commonError_fullLift_reduction433 π hi (σ.comp f) (hc.comp cf) r
  · rw [Fintype.card_fin]
    exact ⟨B.pull f c.e.symm.surjective cf hp.ne_zero⟩

theorem AtCompletions.on_quotient (M : Frame K)
    (H : AtCompletions F p π ρ χ w a N)
    (hp : Irreducible π) (hi : IsAdic 𝔪) :
    HeightOnQuotient p M π ρ χ w a N := by
  obtain ⟨S,P,hN,hn,hr,hc,hP,red,det,full,fam⟩ := H
  have sp : M.sites.Supported S (P.comp ((Y).proj S)) := by
    apply M.site_support (transitive K)
    intro v hv x hx
    rw [MonoidHom.comp_apply,(Y).kill S v hv x hx,map_one]
  have sd : M.sites.Supported S χ.rangeRestrict :=
    fun b hb g hg => Subtype.ext ((M.support_iff (A:=χ) (S:=S)).mpr hc b hb g hg)
  have sr := (M.support_iff (S := S) (A := ρ)).mpr hr
  have sc := (M.support_iff (S := S) (A := χ)).mpr hc
  refine ⟨S,P,hn,sr,sc,hP,?_⟩
  refine Approximation.mk hN hn (hP.comp_continuous ((Y).quotient S).continuous)
    sp sd red det full ?_
  intro v hv
  have L := FamilyAtCompletion.chart M (base v) (fam (base v) hv) hp hi
  exact L

theorem at_completions_iff [IsTopologicalRing R] (M : Frame K)
    (hp : Irreducible π) (hi : IsAdic 𝔪) :
    FiniteApproximations p M π ρ χ ↔ ApproximationsAtCompletions F p π ρ χ := by
  constructor
  · intro H
    refine ⟨H.residual,H.continuous,H.finite,H.det,?_⟩
    intro d hd s e Q mult q big
    obtain ⟨a₀,_,N₀,h⟩ := H.approximations d hd s e Q mult q big
    let b := max d (2 * (s + TameBounds.maxGap R n) + d)
    refine ⟨max a₀ b,le_max_right _ _,N₀,?_⟩
    exact fun m hm => AtCompletions.raise_depth F
      (HeightOnQuotient.at_completions F (h m hm) hp) (le_max_left _ _)
  · intro H
    refine ⟨H.residual,H.continuous,H.finite,H.det,?_⟩
    intro d hd s e Q mult q big
    obtain ⟨a₀,h₀,N₀,h⟩ := H.lifts d hd s e Q mult q big
    refine ⟨a₀,?_,N₀,fun m hm => AtCompletions.on_quotient F M (h m hm) hp hi⟩
    unfold AuxTame.depth
    omega

#print axioms Approximation.at_completion
#print axioms AtCompletions.on_quotient
#print axioms at_completions_iff
end GlobalProof.FF
end
