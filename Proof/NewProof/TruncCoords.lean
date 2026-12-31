module

public import NewProof.StateMarks

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Keeping the initial field, the determinant and all characters in the
finite joint image. The number of variables before specialization and
the size of the ramification set do not enter the degree bound. -/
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


abbrev Extras (k E D : Type) [Field k] (m : ℕ) := (kˣ × E) × Vec D m

def extras {m : ℕ} (ρ : G →* GL ι k) (ε : G →* E) (θ : G →* Vec D m) :
    G →* Extras k E D m := ((GeneralLinearGroup.det.comp ρ).prod ε).prod θ

def prescribe (k E D : Type) [Field k] [CharP k p] [CommGroup E] [Fintype D]
    (hh : 1 ≤ h) (hr : h ≤ p^r) : Extras k E D (p^r) →* (Alg D k h)ˣ :=
  ((umap (scalar h)).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))) *
  ((torus D k hh hr).comp (MonoidHom.snd _ _))

omit [DecidableEq D] [DecidableEq P] [TopologicalSpace G] in
theorem prescribed (hh : 1 ≤ h) (hr : h ≤ p^r) (g : G) (θ : G →* Vec D (p^r)) (ε : G →* E) :
    delta hh hr g ρ θ = prescribe k E D hh hr (extras ρ ε θ g) :=
  congrArg (· * torus D k hh hr (θ g)) (GeneralLinearGroup.map_det (scalar h) (ρ g))

omit [DecidableEq D] [DecidableEq P] [TopologicalSpace G] in
theorem red_delta (hj : 1 ≤ j) (le : j ≤ h) (hr : h ≤ p^r) (g : G) (θ : G →* Vec D (p^r)) :
    umap (reduce le) (delta (hj.trans le) hr g ρ θ) = delta hj (le.trans hr) g ρ θ := by
  unfold delta
  rw [map_mul,red_torus hj]
  exact congrArg (· * _) (GeneralLinearGroup.map_det (reduce le) (conGL D h (ρ g))).symm

omit [Fintype D] [DecidableEq D] [DecidableEq P] [Fact p.Prime] [CharP k p] in
theorem extras_lc (W : Base X σ ρ ε p r h) (hc : IsLocallyConstant (θ : G → Vec D (p^r))) :
    IsLocallyConstant (extras ρ ε θ : G → Extras k E D (p^r)) :=
  lc_pair (lc_pair (W.residual.comp GeneralLinearGroup.det) W.ext Prod.mk) hc Prod.mk

theorem lc_injective {Y H K : Type} [TopologicalSpace Y] {f : Y → H} (v : H → K)
    (hv : Function.Injective v) (e : IsLocallyConstant (v ∘ f)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [e.eventually_eq x] with z hz
  exact hv hz

variable [Fintype I] [DecidableEq I]

def costBound (ι k D : Type) [Fintype ι] [Field k] [Fintype D]
    (p' r : ℕ) [Fact p'.Prime] [CharP k p'] (hj : 1 ≤ j) :=
  matrixCost (k := k) p' D ι hj + (0 + (p'^r-1)*Fintype.card D)

omit [DecidableEq P] [DecidableEq D] [CharP k p] [DecidableEq I] [TopologicalSpace G] in
theorem read_extras [Finite k] [Finite E] (θ' : G →* Vec (D × I) (p^r)) (g : G) :
    Read p (0 + (p^r-1)*Fintype.card D) (fun s => extras ρ ε ((merge (p^r) D s).comp θ') g) :=
  (Read.const (d := 0) (GeneralLinearGroup.det (ρ g),ε g)).pair (read_merge (θ' g))

omit [DecidableEq P] [DecidableEq D] [TopologicalSpace G] in
theorem read_matrix_pair [Finite k] [Finite E] (hj : 1 ≤ j)
    (A : GL ι (Alg (D × I) k j)) (θ' : G →* Vec (D × I) (p^r)) (g : G) :
    Read p (costBound ι k D p r hj)
      (fun s => (specGL j s A,extras ρ ε ((merge (p^r) D s).comp θ') g)) := by
  let : Finite (Alg D k j) := finite_alg
  exact (matrix_read (p := p) hj A).pair (read_extras θ' g)

#print axioms read_matrix_pair
end NewProof.Trunc
end
