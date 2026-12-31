module

public import NewProof.TruncGL
public import NewProof.ElementaryAction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The extension associated to a prescribed determinant. T records
the abelian coordinates, including the determinant of the residue matrix.
Only the relevant fibres of the projection have to be inhabited. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Moving
variable {T G Γ R : Type} [CommGroup T] [Group G] [Group Γ] [CommRing R]


def fixed (ι : Type) [DecidableEq ι] [Fintype ι] (d : T →* Rˣ) :
    Subgroup (GL ι R × T) where
  carrier := {x | GeneralLinearGroup.det x.1 = d x.2}
  one_mem' := (map_one _).trans (map_one _).symm
  mul_mem' := by
    intro x y hx hy
    change GeneralLinearGroup.det (x.1*y.1) = d (x.2*y.2)
    rw [map_mul,map_mul,hx,hy]
  inv_mem' := by
    intro x hx
    change GeneralLinearGroup.det (x.1)⁻¹ = d (x.2)⁻¹
    rw [map_inv,map_inv,hx]

variable {d : T →* Rˣ}

abbrev mat (ι : Type) [Fintype ι] [DecidableEq ι] (d : T →* Rˣ) :
    fixed ι d →* GL ι R := (MonoidHom.fst _ _).comp (fixed ι d).subtype
abbrev aux (ι : Type) [Fintype ι] [DecidableEq ι] (d : T →* Rˣ) :
    fixed ι d →* T := (MonoidHom.snd _ _).comp (fixed ι d).subtype

theorem mat_det (x : fixed ι d) : GeneralLinearGroup.det (mat ι d x) = d (aux ι d x) :=
  x.property

theorem fixed_ext {x y : fixed ι d} (h : mat ι d x = mat ι d y)
    (e : aux ι d x = aux ι d y) : x = y := Subtype.ext (Prod.ext h e)

def pack (d : T →* Rˣ) (B : G →* GL ι R) (b : G →* T)
    (e : ∀ g, GeneralLinearGroup.det (B g) = d (b g)) : G →* fixed ι d :=
  (B.prod b).codRestrict (fixed ι d) e

variable (d' : T →* (Alg D k (j+1))ˣ)
abbrev stage (ι : Type) [Fintype ι] [DecidableEq ι] (d' : T →* (Alg D k (j+1))ˣ) :
    fixed ι d' →* GL ι (Alg D k j) × T :=
  ((redGL (Nat.le_succ j)).comp (mat ι d')).prod (aux ι d')

theorem stage_mem (x : fixed ι d') :
    x ∈ (stage ι d').ker ↔ mat ι d' x ∈ gamma (aug D k (j+1)) j ∧ aux ι d' x = 1 := by
  have ec : x ∈ (stage ι d').ker ↔ redGL (Nat.le_succ j) (mat ι d' x) = 1 ∧ aux ι d' x = 1 :=
    ⟨fun h => ⟨congrArg Prod.fst (MonoidHom.mem_ker.mp h),congrArg Prod.snd (MonoidHom.mem_ker.mp h)⟩,
      fun h => MonoidHom.mem_ker.mpr (Prod.ext h.1 h.2)⟩
  rw [ec]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨⟨?_,MonoidHom.mem_ker.mpr (by rw [mat_det,e,map_one])⟩,e⟩
    rw [Mixed.layer_principal _ (Nat.le_succ j)]
    exact h
  · rintro ⟨h,e⟩
    have hc := gamma_principal h
    rw [Mixed.layer_principal _ (Nat.le_succ j)] at hc
    exact ⟨hc,e⟩

variable {M : Type} [AddCommGroup M] (u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j))

def embed (v : M) : fixed ι d' :=
  ⟨(u.inc v,1),((mem_gamma.mp (u.mem v)).2).trans (map_one d').symm⟩

def stage_kernel : Kernel M (stage ι d').ker where
  inc := embed d' u
  add v w := fixed_ext (u.add v w) (one_mul _).symm
  mem v := (stage_mem d' _).mpr ⟨u.mem v,rfl⟩
  onto x hx := by
    obtain ⟨h,e⟩ := (stage_mem d' x).mp hx
    obtain ⟨v,hv⟩ := u.onto _ h
    exact ⟨v,fixed_ext hv e.symm⟩
  inj := fun _ _ e => u.inj (congrArg (mat ι d') e)

theorem stage_comm (hj : 2 ≤ j) (K : Subgroup G)
    (U : G →* fixed ι d')
    (hc : ⁅K.map ((mat ι d').comp U),K.map ((mat ι d').comp U)⁆ = gamma (aug D k (j+1)) 2) :
    (stage ι d').ker ≤ (⁅K,K⁆).map U := by
  intro x hx
  obtain ⟨ha,he⟩ := (stage_mem d' _).mp hx
  obtain ⟨g,hg,eq,h⟩ := lift_commutator K hc (gamma_anti hj ha)
  exact ⟨g,hg,fixed_ext eq ((h ((aux ι d').comp U)).trans he.symm)⟩

#print axioms stage_kernel
#print axioms stage_comm
end NewProof.Trunc
end
