module

public import NewProof.DetBatch
public import NewProof.TopGenerators
public import NewProof.TruncMarks

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The simultaneous choice of variables, annihilation of the obstruction,
temporary ramification and its replacement. In the conclusion the newly
introduced primes have the two exact inertia signs and trivial Frobenius. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Moving
variable {T G Γ R : Type} [CommGroup T] [Group G] [Group Γ] [CommRing R]
open NewProof.Inertia NewProof.Blocks
variable {P B L : Type} [TopologicalSpace G] {X : Sites G P B}
  {σ : G →* Γ} {ρ : G →* GL ι k} {d : T →* (Alg D k (j+1))ˣ}
  {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j)}
  {a : Γ →* (M ≃ₗ[ZMod p] M)} {t : L → B}
local notation "J" => (GL ι (Alg D k j) × T)
variable [Fintype I] [Fintype L] [DecidableEq P] {bnd : ℕ} {hj : 1 ≤ j}

variable [Fact p.Prime] [Module (ZMod p) k] [Finite k] [Finite D] [Finite T]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Fintype Γ]
  {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p}


namespace Batch
variable (A : Batch X σ ρ d t I p bnd hj)

theorem advance [Finite M] (i₀ : ι) (hj₂ : 2 ≤ j)
    (u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j))
    (hs : Function.Surjective σ) (inc : σ.ker ≤ ρ.ker)
    (ar : ∀ a : Γ →* (M ≃ₗ[ZMod p] M), Nonempty (Inputs X σ a χ inv (places X t)))
    (th : ArithmeticAt X σ χ p (places X t)) (dt : X.Distinct t)
    (mark : ∀ s, s.Nonempty → Marks σ.ker ((MonoidHom.fst _ _).comp (A.joint s)) hj₂)
    (big : (bnd+bnd+bnd+bnd)*(p-1)*equationCount J M p < Fintype.card I)
    (avoid : Finset P) :
    ∃ (s : Finset I) (S : Finset P) (V : G →* GL ι (Alg D k (j+1))),
      s.Nonempty ∧ places X t ⊆ S ∧ IsLocallyConstant (V : G → GL ι (Alg D k (j+1))) ∧
      X.Supported S V ∧ (∀ g, redGL (Nat.le_succ j) (V g) = (A.joint s g).1) ∧
      (∀ g, GeneralLinearGroup.det (V g) = d (A.joint s g).2) ∧
      (∀ i, ∃ C ∈ gamma (ι := ι) (aug D k (j+1)) j,
        ∀ x : X.decomp (t i), V x = C * mat ι d (A.target s i x) * C⁻¹) ∧
      ∀ z ∈ S, z ∉ places X t → z ∉ avoid ∧ ∃ b, X.prime b = z ∧ X.Split σ.ker b ∧
        A.joint s (X.φ b) = 1 ∧ V (X.φ b) = 1 ∧ ∃ a : Tag D ι k j, V (X.τ b) = generator a ∨
          V (X.τ b) = (generator a)⁻¹ := by
  classical
  let : Finite (Alg D k j) := finite_alg
  let : Finite (Alg D k (j+1)) := finite_alg
  let : Fintype (Tag D ι k j) := @Fintype.ofFinite _ finite_tags
  let := Mixed.gamma_normal (ι := ι) (aug D k (j+1)) j
  have triv (g : G) (hg : g ∈ σ.ker) : ((conGL D (j+1)).comp ρ) g = 1 := by
    rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp (inc hg),map_one]
  obtain ⟨a,ha⟩ := u.action_descend (p := p) ((conGL D (j+1)).comp ρ) hs (fun g hg x _ =>
    by rw [triv g hg,one_mul,mul_one])
  obtain ⟨F,hF,ht⟩ := A.realize i₀ ha
  obtain ⟨v,hv,span⟩ := top_span (p := p) u i₀ hj
  have hc (s : Finset I) (hn : s.Nonempty) (V : G →* fixed ι d)
      (pr : ∀ g, stage ι d (V g) = F.joint s g) : (stage ι d).ker ≤ (⁅σ.ker,σ.ker⁆).map V := by
    rw [hF] at pr
    have e (g : G) : redGL (Nat.le_succ j) (((mat ι d).comp V) g) = (A.joint s g).1 :=
      congrArg Prod.fst (pr g)
    have hh := (mark s hn).higher (U := (mat ι d).comp V) (Nat.le_succ j) e
    apply stage_comm d hj₂ _ _ (hh.comm (p := p) i₀ ?_)
    intro g hg
    rw [← red_res hj (Nat.le_succ j),e,A.residual,MonoidHom.mem_ker.mp (inc hg)]
  obtain ⟨s,S,V,hn,le,lc,su,pr,old,new⟩ :=
    F.finish (ar a).some dt th big v span hc avoid
  rw [hF] at pr
  have su' : X.Supported S ((mat ι d).comp V) := by
    intro b hb x hx
    rw [MonoidHom.comp_apply,su b hb x hx,map_one]
  refine ⟨s,S,(mat ι d).comp V,hn,le,lc.comp (mat ι d),su',fun g => congrArg Prod.fst (pr g),
    fun g => (mat_det (V g)).trans (congrArg d (congrArg Prod.snd (pr g))),?_,?_⟩
  · intro i
    obtain ⟨c,ec,eq⟩ := old i
    refine ⟨mat ι d c,((stage_mem d c).mp ec).1,?_⟩
    intro x
    rw [MonoidHom.comp_apply,eq,ht,map_mul,map_mul,map_inv]
  · intro z hz hzo
    obtain ⟨hz',b,hb,hsp,hφ,w,hw⟩ := new z hz hzo
    refine ⟨hz',b,hb,hsp,(pr _).symm.trans (by rw [hφ,map_one]),
      by rw [MonoidHom.comp_apply,hφ,map_one],?_⟩
    rw [MonoidHom.comp_apply,hw]
    cases w with
    | inl i => exact ⟨i,Or.inl (hv i)⟩
    | inr i =>
      refine ⟨i,Or.inr ?_⟩
      change u.inc (-v i) = _
      rw [u.neg,hv]

#print axioms advance
end Batch
end NewProof.Trunc
end
