module

public import NewProof.FirstLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Partial first-order systems, indexed by the set of marks already
installed. The initial system is the constant lift with zero characters. -/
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

variable [Fintype L] {t : L → B} {Y : Finset (D × Kind ι k)}


structure Partial (W : Base X σ ρ ε p r h) (t : L → B) (Y : Finset (D × Kind ι k)) where
  A : G →* Pair D ι k (p^r)
  dist : X.Distinct t
  data : First W (places X t) A
  label : L → Shape D ι k h
  wit : ∀ i, Witness W (sndM A) (fstM A) W.two (t i) (label i)
  marks : ∀ z ∈ Y, ∃ i, X.prime (t i) ∉ W.init ∧ label i = .marked z.1 z.2

def Done (W : Base X σ ρ ε p r h) (Y : Finset (D × Kind ι k)) :=
  ∃ (L : Type) (_ : Fintype L) (t : L → B), Nonempty (Partial W t Y)

def basic (ρ : G →* GL ι k) (D : Type) (m : ℕ) : G →* Pair D ι k m :=
  ((conGL D 2).comp ρ).prod 1

omit [DecidableEq D] [DecidableEq P] in
theorem basic_first (W : Base X σ ρ ε p r h) :
    First W W.init (basic ρ D (p^r)) := by
  refine ⟨Subset.refl _,W.residual.comp (fun Y => (conGL D 2 Y,1)),?_,?_,?_⟩
  · intro b hb x hx
    exact Prod.ext (by change conGL D 2 (ρ x) = 1; rw [W.ram b hb x hx,map_one]) rfl
  · intro x
    exact res_con _ _
  · intro x
    have e : sndM (basic ρ D (p^r)) x = 1 := rfl
    rw [delta,e,map_one,mul_one]
    rfl

omit [DecidableEq P] in
theorem basic_wit (W : Base X σ ρ ε p r h) (e : X.prime b ∈ W.init) :
    Witness W (sndM (basic ρ D (p^r))) (fstM (basic ρ D (p^r))) W.two b .zero := by
  let V := (conGL D h).comp (ρ.comp (X.decomp b).subtype)
  refine ⟨V,⟨(W.residual.comp_continuous continuous_subtype_val).comp (conGL D h),
    ?_,fun _ => ⟨fun _ _ => rfl,1,Subgroup.one_mem _,?_⟩,fun ne => (ne e).elim⟩,fun _ => rfl⟩
  · intro x
    have hx : sndM (basic ρ D (p^r)) x = 1 := rfl
    rw [delta,hx,map_one,mul_one]
    rfl
  · intro x
    rw [one_mul,inv_one,mul_one]
    rfl

theorem start (W : Base X σ ρ ε p r h) : Done W (∅ : Finset (D × Kind ι k)) := by
  let L := ↥W.init
  choose f hf using fun z : L => W.frame z.val z.property
  have dist : X.Distinct f := by
    intro a b e
    exact Subtype.ext ((hf a).symm.trans (e.trans (hf b)))
  have eq : places X f = W.init := by
    ext z
    simp only [places,mem_image,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,rfl⟩
      exact (hf i).symm ▸ i.property
    · intro hz
      exact ⟨⟨z,hz⟩,hf _⟩
  refine ⟨L,inferInstance,f,⟨⟨basic ρ D _,dist,eq.symm ▸ basic_first W,fun _ => .zero,
    fun i => basic_wit W ?_,?_⟩⟩⟩
  · exact (hf i).symm ▸ i.property
  · simp

theorem Partial.finish (H : Partial W t Y) (full : ∀ z, z ∈ Y) : Reached W D 2 := by
  choose f out he using fun z => H.marks z (full z)
  have inj : Function.Injective f := by
    intro z y e
    obtain ⟨h₁,h₂⟩ := Shape.marked.inj ((he z).symm.trans ((congrArg H.label e).trans (he y)))
    exact Prod.ext h₁ h₂
  exact build_state W le_rfl W.two H.dist H.data.inc (fstM H.A) (sndM H.A)
    (H.data.lc.comp Prod.fst) (H.data.lc.comp Prod.snd)
    (fun b hb g hg => congrArg Prod.fst (H.data.supp b hb g hg))
    (fun b hb g hg => congrArg Prod.snd (H.data.supp b hb g hg))
    H.data.res H.data.det H.label H.wit ⟨f,inj,fun z => ⟨out z,he z⟩⟩

#print axioms start
#print axioms Partial.finish
end NewProof.Trunc
end
