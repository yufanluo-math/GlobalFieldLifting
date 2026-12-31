module

public import NewProof.TemporaryCoefficients

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The embedding kernel and its action in the joint pullback
-/
noncomputable section
namespace NewProof.Temporary.fiber
open Matrix Graded LiftingAudit Moving
variable {R ι J G Γ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group J] [Group G] [Group Γ]
    {π : R} {I : Ideal R} {p a m w : ℕ} [IsDomain R]
    (A : J →* GL ι (trunc I m)) (δ : J →* Rˣ) (ha : a ≤ m)
    (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)

/-- Insert the determinant-one kernel with trivial joint coordinates. -/
def insert (v : T ι I w) : fiber A δ ha w := by
  let K := matrixKernel ι hI hπ hw
  have h := K.mem v
  refine ⟨(K.inc v,1),?_,?_⟩
  · have hp := gamma_principal h
    rw [Mixed.layer_principal I (Nat.le_add_right a w),MonoidHom.mem_ker] at hp
    exact hp.trans (by simp)
  · exact (mem_gamma.mp h).2.trans (by simp)

def kernel : Kernel (T ι I w) (pr A δ ha w).ker where
  inc := insert A δ ha hI hπ hw
  add v u := ext ((matrixKernel ι hI hπ hw).add v u) (one_mul _).symm
  mem _ := rfl
  onto x hx := by
    obtain ⟨v,hv⟩ := (matrixKernel ι hI hπ hw).onto _ (gamma hx)
    exact ⟨v,ext hv (MonoidHom.mem_ker.mp hx).symm⟩
  inj := fun _ _ h => (matrixKernel ι hI hπ hw).inj (congrArg (mat A δ ha w) h)

theorem mat_inc (v : T ι I w) :
    mat A δ ha w ((kernel A δ ha hI hπ hw).inc v) = (matrixKernel ι hI hπ hw).inc v := rfl

theorem pr_inc (v : T ι I w) :
    pr A δ ha w ((kernel A δ ha hI hπ hw).inc v) = 1 := rfl

theorem short_inc (v : T ι I w) :
    shorten A δ ha w ((kernel A δ le_rfl hI hπ (hw.trans ha)).inc v) =
      (kernel A δ ha hI hπ hw).inc (proj I w (π^(m-a)) • v) :=
  ext (matrixKernel_shorten hI hπ hw ha v) rfl

variable {A δ} {D : G →* J} {σ : G →* Γ} {Q : Γ →* GL ι (trunc I w)}

omit [IsDomain R] in
theorem width {g : G} {x : fiber A δ ha w} (hx : pr A δ ha w x = D g)
    (hQ : ∀ g, GeneralLinearGroup.map (red I (hw.trans ha)) (A (D g)) = Q (σ g)) :
    GeneralLinearGroup.map (red I (Nat.le_add_left w a)) (mat A δ ha w x) = Q (σ g) := by
  rw [← Mixed.red_chain I hw (Nat.le_add_right a w),eq,hx,Mixed.red_chain,hQ]

theorem acts (p : ℕ) [Module (ZMod p) (T ι I w)] (δ : J →* Rˣ)
    (hQ : ∀ g, GeneralLinearGroup.map (red I (hw.trans ha)) (A (D g)) = Q (σ g)) :
    Inertia.Action (pr A δ ha w) (kernel A δ ha hI hπ hw) D σ (action p Q) := by
  intro g x hx v
  apply ext
  · rw [map_mul,map_mul,map_inv,mat_inc,mat_inc,matrixKernel_action,width ha hw hx hQ]
    rfl
  · rw [map_mul,map_mul,map_inv,pr_inc,pr_inc,mul_one,mul_inv_cancel]

#print axioms short_inc
#print axioms acts
end NewProof.Temporary.fiber
end
