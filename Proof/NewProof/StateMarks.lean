module

public import NewProof.TruncTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The local witnesses produce the marked matrix directions on the
kernel of σ. The selected labels give an injective marking of every
nonempty block specialization. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]
variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D] [Fintype L]
    {t : L → B} {b : B} {θ : G →* Vec D (p^r)} {u : Shape D ι k h}
    {V : X.decomp b →* GL ι (Alg D k h)}

namespace State
variable (A : State W D t j)


theorem hj (A : State W D t j) : 1 ≤ j := (show 1 ≤ 2 by decide).trans A.lb

theorem res_target (i : L) (x : X.decomp (t i)) : resGL W.hh (A.localRep i x) = ρ x := by
  rw [← red_res A.hj A.le,A.agree,A.residual]

theorem marked_image : Marks σ.ker A.A A.lb := by
  intro i u
  obtain ⟨f,_,hf⟩ := A.marks
  let l := f (i,u)
  obtain ⟨out,hl⟩ := hf (i,u)
  have hm : A.label l = .marked i u := hl
  obtain ⟨sp,_,_,_,_,C,hC,e⟩ := (A.target l).fresh out
  rw [hm,Shape.inertia] at e
  let x := localTame X (t l)
  refine ⟨x.val,W.small (sp x.property),?_⟩
  rw [← A.agree l x,red_red]
  have hv : first W.hh i u ∈ principal (aug D k h) 1 := by
    rw [mem_principal,first_val,add_sub_cancel_left]
    exact tangent_deep _ _
  have he := (Mixed.layer_difference W.two).mp (conjugation_first hv hC)
  change (redGL W.two (A.localRep l (localTame X (t l)))).val = _
  rw [e,show redGL W.two (C * first W.hh i u * C⁻¹) = redGL W.two (first W.hh i u)
    from he,red_first (by decide : 1 ≤ 2),first_val]

variable [Fintype I] [DecidableEq I] (F : State W (D × I) t j)

theorem selected_marks {s : Finset I} (hn : s.Nonempty) :
    ∃ f : D × Kind ι k → L, Function.Injective f ∧
      ∀ z, X.prime (t (f z)) ∉ W.init ∧ (F.label (f z)).select s = .marked z.1 z.2 := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨g,hg,h⟩ := F.marks
  refine ⟨fun z => g ((z.1,a),z.2),?_,?_⟩
  · intro z z' e
    have he := hg e
    exact congrArg (fun w : (D × I) × Kind ι k => (w.1.1,w.2)) he
  · rintro ⟨i,u⟩
    obtain ⟨e,eq⟩ := h ((i,a),u)
    exact ⟨e,by rw [eq,Shape.select,if_pos ha]⟩

def select (s : Finset I) (hn : s.Nonempty) : State W D t j where
  lb := F.lb
  le := F.le
  dist := F.dist
  old := F.old
  A := (specGL j s).comp F.A
  θ := (merge (p^r) D s).comp F.θ
  lc := F.lc.comp (specGL j s)
  ct := F.ct.comp (merge (p^r) D s)
  supp b hb x hx := by rw [MonoidHom.comp_apply,F.supp b hb x hx,map_one]
  supt b hb x hx := by rw [MonoidHom.comp_apply,F.supt b hb x hx,map_one]
  residual g := (res_specGL _ s _).trans (F.residual g)
  det g := (GeneralLinearGroup.map_det (specialize j s) (F.A g)).trans
    ((congrArg (umap (specialize j s)) (F.det g)).trans (spec_delta s F.θ _ _ _))
  label i := (F.label i).select s
  localRep i := (specGL h s).comp (F.localRep i)
  target i := (F.target i).select s
  agree i x := by rw [MonoidHom.comp_apply,red_specGL,F.agree]; rfl
  marks := F.selected_marks hn

#print axioms marked_image
#print axioms select
end State
end NewProof.Trunc
end
