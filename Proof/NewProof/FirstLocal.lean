module

public import NewProof.FirstKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Elementary twists preserve the local witness on every preceding
decomposition group. Their character component is unchanged there. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]

variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D]
variable {S : Finset P} {A A' : G →* Pair D ι k (p^r)}
    {θ θ' : G →* Vec D (p^r)} {b : B} {v : Shape D ι k h}


structure First (W : Base X σ ρ ε p r h) (S : Finset P) (A : G →* Pair D ι k (p^r)) : Prop where
  inc : W.init ⊆ S
  lc : IsLocallyConstant A
  supp : X.Supported S A
  res : ∀ g, resGL (by decide : 1 ≤ 2) (A g).1 = ρ g
  det : ∀ g, GeneralLinearGroup.det (A g).1 =
    delta (by decide : 1 ≤ 2) (W.two.trans W.cap) g ρ (sndM A)

omit [DecidableEq P] in
theorem Target.change_character {V : X.decomp b →* GL ι (Alg D k h)}
    (hV : Target W θ b v V)
    (e : ∀ g ∈ X.decomp b, θ' g = θ g) : Target W θ' b v V := by
  refine ⟨hV.lc,?_,?_,?_⟩
  · intro x
    rw [hV.det,delta,delta,e _ x.property]
  · intro old
    exact ⟨fun g hg => MonoidHom.mem_ker.mpr ((e g hg).trans ((hV.old old).1 hg)),(hV.old old).2⟩
  · intro out
    obtain ⟨sp,hw,hf,hc,ht,he⟩ := hV.fresh out
    exact ⟨sp,hw,hf,(e _ (X.φmem b)).trans hc,(e _ (X.ile _ (X.τmem b))).trans ht,he⟩

omit [DecidableEq P] in
theorem transport (old : Witness W (sndM A) (fstM A) W.two b v)
    (ha : X.ConjugateAt (coupling D ι k (W.two.trans W.cap)) A A' b) :
    Witness W (sndM A') (fstM A') W.two b v := by
  obtain ⟨V,hV,ag⟩ := old
  obtain ⟨C,hC,he⟩ := ha
  have hc (g) (hg : g ∈ X.decomp b) : sndM A' g = sndM A g := by
    change (A' g).2 = (A g).2
    rw [he g hg,Prod.snd_mul,Prod.snd_mul,Prod.snd_inv,mul_comm C.2,mul_inv_cancel_right]
  obtain ⟨U,hU⟩ := surj_GL (by decide : 1 ≤ 2) W.two C.1
  have hm : U ∈ principal (aug D k h) 1 := by
    rw [principal_iff W.hh,← red_res (by decide : 1 ≤ 2) W.two,hU]
    exact ((coupled _).mp hC).1
  refine ⟨byMatrix U V,(hV.change_character hc).conj hm,?_⟩
  intro g
  change redGL W.two (U*V g*U⁻¹) = (A' g).1
  rw [map_mul,map_mul,map_inv,hU,ag,he _ g.property]
  rfl

namespace First
variable (H : First W S A)

include H in
omit [DecidableEq D] [DecidableEq P] in
theorem small (g : G) (hg : g ∈ σ.ker) :
    A g ∈ coupling D ι k (W.two.trans W.cap) := by
  have he := MonoidHom.mem_ker.mp (W.large hg)
  rw [coupled,H.res,H.det,delta,he,map_one,map_one,one_mul]
  exact ⟨rfl,rfl⟩

include H in
omit [DecidableEq D] [DecidableEq P] in
theorem close {S' : Finset P} (inc : S ⊆ S') (hc : IsLocallyConstant A')
    (su : X.Supported S' A')
    (cl : ∀ g, A' g * (A g)⁻¹ ∈ coupling D ι k (W.two.trans W.cap)) :
    First W S' A' := by
  refine ⟨H.inc.trans inc,hc,su,?_,?_⟩
  · intro g
    have e := ((coupled _).mp (cl g)).1
    rwa [Prod.fst_mul,Prod.fst_inv,map_mul,map_inv,H.res,mul_inv_eq_one] at e
  · intro g
    have e := ((coupled _).mp (cl g)).2
    rw [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,map_mul,map_inv,map_mul,map_inv,
      H.det,delta] at e
    rw [delta]
    rw [← div_eq_mul_inv,div_eq_iff_eq_mul] at e
    rw [e]
    change _ * (_ * torus _ _ _ _ (A g).2) = _ * torus _ _ _ _ (A' g).2
    simp [mul_assoc,mul_left_comm,mul_comm]

#print axioms transport
#print axioms close
end First
end NewProof.Trunc
end
