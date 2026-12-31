module

public import NewProof.TruncCoords

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The actual family of joint representations and the lifts on
decomposition groups at all Boolean specializations. -/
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

open NewProof.Blocks

namespace State
variable [Fintype I] [DecidableEq I] (F : State W (D × I) t j) (le : j+1 ≤ h)


def chars (s : Finset I) := (merge (p^r) D s).comp F.θ
def external (s : Finset I) := extras ρ ε (F.chars s)
def atStage (s : Finset I) := ((specGL j s).comp F.A).prod (F.external s)
def nextLocal (s : Finset I) (i : L) :=
  (specGL (j+1) s).comp ((redGL le).comp (F.localRep i))

def requested (W : Base X σ ρ ε p r h) (D : Type) [Fintype D] (le : j+1 ≤ h) :=
  prescribe k E D (Nat.le_add_left 1 j) (le.trans W.cap)

theorem local_det (s : Finset I) (i : L) (x : X.decomp (t i)) :
    GeneralLinearGroup.det (F.nextLocal le s i x) = requested W D le (F.external s x) := by
  let hj := Nat.le_add_left 1 j
  rw [nextLocal,MonoidHom.comp_apply,MonoidHom.comp_apply,← red_specGL]
  have he := ((F.target i).select s).det x
  exact (GeneralLinearGroup.map_det (reduce le) _).trans
    ((congrArg (umap (reduce le)) he).trans
      ((red_delta hj le W.cap _ (F.chars s)).trans (prescribed hj _ _ _ ε)))

def atLocal (s : Finset I) (i : L) :=
  pack (requested W D le) (F.nextLocal le s i)
    ((F.external s).comp (X.decomp (t i)).subtype) (F.local_det le s i)

theorem stage_lift (s : Finset I) (i : L) (x : X.decomp (t i)) :
    stage ι (requested W D le) (F.atLocal le s i x) = F.atStage s x := by
  refine Prod.ext ?_ rfl
  change redGL (Nat.le_succ j) (specGL (j+1) s (redGL le (F.localRep i x))) =
    specGL j s (F.A x)
  rw [red_specGL,red_red,F.agree]

theorem stage_det (s : Finset I) (g : G) :
    GeneralLinearGroup.det (F.atStage s g).1 =
      umap (reduce (Nat.le_succ j)) (requested W D le (F.external s g)) := by
  have h := (GeneralLinearGroup.map_det (specialize j s) (F.A g)).trans
    ((congrArg (umap (specialize j s)) (F.det g)).trans (spec_delta s F.θ _ _ _))
  have he := prescribed (Nat.le_add_left 1 j) (le.trans W.cap) g (F.chars s) ε (ρ := ρ)
  exact h.trans ((red_delta F.hj (Nat.le_succ j) (le.trans W.cap) g (F.chars s)).symm.trans
    (congrArg (umap (reduce (Nat.le_succ j))) he))

theorem local_lc (s : Finset I) (i : L) : IsLocallyConstant (F.atLocal le s i) := by
  apply lc_injective Subtype.val Subtype.val_injective
  exact lc_pair (((F.target i).lc.comp (redGL le)).comp (specGL (j+1) s))
    ((extras_lc W (F.ct.comp (merge (p^r) D s))).comp_continuous continuous_subtype_val) Prod.mk

theorem global_lc (s : Finset I) : IsLocallyConstant (F.atStage s) :=
  lc_pair (F.lc.comp (specGL j s)) (extras_lc W (F.ct.comp (merge (p^r) D s))) Prod.mk

theorem global_res (s : Finset I) (g : G) :
    resGL F.hj (F.atStage s g).1 = ρ g :=
  (res_specGL _ s _).trans (F.residual _)

theorem global_kernel (s : Finset I) : (F.atStage s).ker ≤ σ.ker := by
  intro g hg
  have e := MonoidHom.mem_ker.mp hg
  apply W.small
  refine ⟨MonoidHom.mem_ker.mpr ?_,MonoidHom.mem_ker.mpr (congrArg (fun x : GL ι (Alg D k j) × Extras k E D (p^r) => x.2.1.2) e)⟩
  rw [← F.global_res s,e,Prod.fst_one,map_one]

theorem global_supp (s : Finset I) : X.Supported (places X t) (F.atStage s) := by
  intro b hb g hg
  have ho : X.prime b ∉ W.init := fun e => hb (F.old e)
  change (specGL j s (F.A g), (GeneralLinearGroup.det (ρ g),ε g),merge (p^r) D s (F.θ g)) = _
  rw [F.supp b hb g hg,W.ram b ho g hg,W.ext_ram b ho g hg,F.supt b hb g hg,
    map_one,map_one,map_one]
  rfl

theorem zero_det (g : G) :
    GeneralLinearGroup.det (conGL D (j+1) (ρ g)) = requested W D le (F.external ∅ g) := by
  change _ = prescribe k E D _ _ (extras ρ ε (F.chars ∅) g)
  rw [← prescribed]
  unfold delta
  have he : F.chars ∅ g = 1 := merge_empty (F.θ g)
  rw [he,map_one,mul_one]

#print axioms stage_det
#print axioms global_kernel
end State
end NewProof.Trunc
end
