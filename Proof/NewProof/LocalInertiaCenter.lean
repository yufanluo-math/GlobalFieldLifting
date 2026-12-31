module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalCentralMove
public import NewProof.LocalFrobIntegral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Families before simultaneous conjugation. Keep inertia fixed
pointwise and let Frobenius move in depth t+w, where t is the common
denominator of the inertia coboundary directions. -/
noncomputable section
namespace NewProof.Local.Inertia
open Matrix LiftingAudit AuxTame IsLocalRing NewProof.Local.Frame

variable {R ι G : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Group G] {H : Subgroup G} {φ : G} {σ₀ σ : G →* GL ι R}
  {π q : R} {w t e a r : ℕ}

def gen (H : Subgroup G) (φ : G) : Option H → G
  | none => φ
  | some i => i.val

def restriction (H : Subgroup G) (σ : G →* GL ι R) (i : H) : GL ι R := σ i.val

theorem normalizes [H.Normal] (σ : G →* GL ι R) (φ : G) :
    Normalizes (restriction H σ) (σ φ) := by
  intro i
  have hm : φ⁻¹ * i.val * φ ∈ H := by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (inferInstance : H.Normal) i.val i.property φ⁻¹
  refine ⟨⟨_,hm⟩,?_⟩
  change (σ φ)⁻¹ * σ i.val * σ φ = σ (φ⁻¹ * i.val * φ)
  rw [map_mul,map_mul,map_inv]

variable [TopologicalSpace R] [TopologicalSpace G]

structure Base (π : R) (w t : ℕ) (H : Subgroup G) (φ : G) (σ₀ σ : G →* GL ι R) : Prop where
  cont : Continuous σ
  det : ∀ g, GeneralLinearGroup.det (σ g) = GeneralLinearGroup.det (σ₀ g)
  inert : restriction H σ = restriction H σ₀
  frob : red π (t+w) (σ φ) = red π (t+w) (σ₀ φ)

theorem Base.normalizes [H.Normal] (b : Base π w t H φ σ₀ σ) :
    Normalizes (restriction H σ₀) (σ φ) := by
  rw [← b.inert]
  exact Inertia.normalizes σ φ

variable [IsTopologicalGroup G]

theorem dense (u : Unramified H φ) :
    (Subgroup.closure (Set.range (gen H φ))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← u.dense]
  apply Subgroup.topologicalClosure_mono
  apply (Subgroup.closure_le _).mpr
  rintro g (rfl|hg)
  · exact Subgroup.subset_closure ⟨none,rfl⟩
  · exact Subgroup.subset_closure ⟨some ⟨g,hg⟩,rfl⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsTopologicalRing R] [T2Space R]
  [H.Normal] [IsAdicComplete (principalAdicIdeal π) R]
  [∀ m, Finite (PrincipalAdicQuotient π m)]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem Base.change (b : Base π w t H φ σ₀ σ) (u : Unramified H φ)
    (hi : IsAdic (principalAdicIdeal π)) {Y : GL ι R}
    (hd : GeneralLinearGroup.det Y = 1) (hc : ∀ i, Commute Y (restriction H σ₀ i))
    (hy : red π (t+w) Y = 1) :
    ∃ τ, Base π w t H φ σ₀ τ ∧ τ φ = Y * σ φ := by
  rw [← b.inert] at hc
  obtain ⟨τ,ht,hdet,he,hx⟩ := u.frobenius_change hi b.cont hd (fun i h => hc ⟨i,h⟩)
  refine ⟨τ,⟨ht,fun g => (hdet g).trans (b.det g),?_,?_⟩,hx⟩
  · exact (funext fun i : H => he i.val i.property).trans b.inert
  · rw [hx,map_mul,hy,one_mul,b.frob]

def cost (w t e : ℕ) := t+t+w+e+1

theorem Base.step (b : Base π w t H φ σ₀ σ) (u : Unramified H φ)
    (hp : Irreducible π) (hi : IsAdic (principalAdicIdeal π))
    (ht : Clears π (boundary (restriction H σ₀)).range t)
    (hq : (Fintype.card ι:R)*q = π^e) (ha : cost w t e ≤ a) (hr : cost r t e ≤ a)
    {z : Cochain (Option H) ι R} (hz : z ∈ allowed π (restriction H σ₀) (σ φ)) :
    ∃ τ, Base π w t H φ σ₀ τ ∧ ∃ P : GL ι R, red π w P = 1 ∧
      CorrectsOn π a r (gen H φ) z σ (representation P τ) := by
  unfold cost at ha hr
  let k := a-t
  have hk : 0 < k := by unfold k; omega
  have hw : t+w ≤ k := by unfold k; omega
  have hm : a+r+e ≤ k+k := by unfold k; omega
  have he : e < a+r := by omega
  have hmk : k ≤ a+r := by unfold k; omega
  have hs : a+r ≤ k+k := by omega
  have hπ : π ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hp.not_isUnit
  obtain ⟨B,hb,hu⟩ := mem_raw.mp (full_denominator hp.ne_zero ht b.normalizes _ hz)
  let U := π^t • z none - delta (σ φ) B
  obtain ⟨Y,hd,hc,hy,hm'⟩ := central_move (U := U) hπ hq he hm hmk hu
  obtain ⟨τ,bt,hτ⟩ := b.change u hi hd hc (red_one_weaken hw hy)
  obtain ⟨P,hP,hP'⟩ := perturb_unit hπ hk B
  refine ⟨τ,bt,P,red_one_weaken (by omega) hP',?_⟩
  have heq (Z : Matrix ι ι R) : π^k • π^t • Z = π^a • Z := by
    rw [smul_smul,← pow_add,show k+t = a by unfold k; omega]
  intro i
  cases i with
  | none =>
    apply conjugate_step (V := σ φ) (W := τ φ) (B := U) hP hs
    · rw [hτ,Units.val_mul,mul_assoc,Units.mul_inv,mul_one]
      exact hm'
    · change π^k • (delta (σ φ) B + (π^t • z none - delta (σ φ) B)) = π^a • z none
      rw [add_sub_cancel,heq]
  | some i =>
    apply conjugate_step (V := σ i.val) (W := τ i.val) (B := 0) hP hs
    · have hi' : τ i.val = σ i.val := congrFun (bt.inert.trans b.inert.symm) i
      rw [hi',Units.mul_inv,smul_zero,add_zero]
    · have hb' : π^t • z (some i) = delta (σ i.val) B := by
        rw [← b.inert] at hb
        exact hb i
      rw [add_zero,← heq]
      exact congrArg (π^k • ·) hb'.symm

#print axioms Base.step
end NewProof.Local.Inertia
