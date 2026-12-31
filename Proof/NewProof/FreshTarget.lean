module

public import NewProof.TruncTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Producing the local lift at a split auxiliary prime. All three
homomorphisms on the decomposition group (global, local and character)
are compared using the same two topological generators. -/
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


omit [Fact p.Prime] [DecidableEq D] [Fintype D] [CharP k p] in
theorem vector_power (z : Vec D (p^r)) : z^(p^r) = 1 := by
  funext i
  rw [Pi.pow_apply]
  apply Multiplicative.toAdd.injective
  change (p^r) • (z i).toAdd = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

omit [DecidableEq D] [DecidableEq P] [CharP k p] in
theorem tame_vec (T : PrimeData X b p j) (ct : IsLocallyConstant θ) :
    T.tame.W ≤ (θ.comp (X.decomp b).subtype).ker := by
  intro x hx
  let z := θ.comp (X.decomp b).subtype
  have hz : IsLocallyConstant z := ct.comp_continuous continuous_subtype_val
  obtain ⟨l,hl⟩ := T.tame.wild z hz _ hx
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (vector_power (z x)))
    (orderOf_dvd_of_pow_eq_one hl)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by rwa [(T.coprime.pow r l).gcd_eq_one] at hd))

variable [Finite k]

omit [DecidableEq P] in
theorem fresh_target (e : X.prime b ∉ W.init) (sp : X.Split (ρ.ker ⊓ ε.ker) b)
    (ct : IsLocallyConstant θ) (hf : θ (X.φ b) = 1) (ht : θ (X.τ b) = u.value (p^r))
    (hj : 1 ≤ j) (le : j ≤ h) (A : G →* GL ι (Alg D k j))
    (hc : IsLocallyConstant A) (res : ∀ g, resGL hj (A g) = ρ g)
    (hφ : A (X.φ b) = 1) (hτ : A (X.τ b) = redGL le (u.inertia W.hh)) :
    ∃ V : X.decomp b →* GL ι (Alg D k h), Target W θ b u V ∧
      ∀ g : X.decomp b, redGL le (V g) = A g := by
  let : Finite (Alg D k j) := finite_alg
  let : Finite (Alg D k h) := finite_alg
  let T := W.tame b e
  let U := u.inertia W.hh
  have rel : 1 * U * 1⁻¹ = U^(W.norm (X.prime b)) := by
    obtain ⟨n,eq⟩ := W.unity b e sp
    have hu : U^(p^r) = 1 := u.period W.hh W.cap W.pos
    rw [eq,pow_add,pow_one,pow_mul,hu,one_pow,inv_one,one_mul]
  obtain ⟨V,hV,hw,hF,hT⟩ := T.tame.realize 1 U rel
  have hρ (g : X.decomp b) : ρ g = 1 := (sp g.property).1
  let z := θ.comp (X.decomp b).subtype
  let d := (torus D k W.hh W.cap).comp z
  have det : GeneralLinearGroup.det.comp V = d := by
    apply T.tame.unique _ _ (hV.comp GeneralLinearGroup.det)
      ((ct.comp_continuous continuous_subtype_val).comp (torus D k W.hh W.cap))
    · intro g hg
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hw hg),map_one]
    · intro g hg
      exact (congrArg (torus D k W.hh W.cap) (MonoidHom.mem_ker.mp (tame_vec T ct hg))).trans
        (map_one _)
    · change GeneralLinearGroup.det (V (localFrob X b)) = torus D k W.hh W.cap (θ (X.φ b))
      rw [hF,hf,map_one,map_one]
    · change GeneralLinearGroup.det (V (localTame X b)) = torus D k W.hh W.cap (θ (X.τ b))
      rw [hT,ht]
      exact u.determinant _ _
  have hd (g : X.decomp b) : GeneralLinearGroup.det (V g) = delta W.hh W.cap g.val ρ θ := by
    rw [delta,hρ,map_one,map_one,one_mul]
    exact DFunLike.congr_fun det g
  refine ⟨V,⟨hV,hd,fun he => (e he).elim,fun _ =>
    ⟨sp,hw,hF,hf,ht,1,Subgroup.one_mem _,by rw [one_mul,inv_one,mul_one]; exact hT⟩⟩,?_⟩
  let B := A.comp (X.decomp b).subtype
  have hl : IsLocallyConstant B := hc.comp_continuous continuous_subtype_val
  have hb : ∀ g, B g ∈ principal (aug D k j) 1 := fun g =>
    (principal_iff hj).mpr ((res _).trans (hρ g))
  have hp : (p : Alg D k j) ∈ aug D k j := by
    let : CharP (Alg D k j) p := char_alg hj
    rw [CharP.cast_eq_zero]; exact Ideal.zero_mem _
  have he : (redGL le).comp V = B := by
    apply T.tame.unique _ _ (hV.comp (redGL le)) hl _ (T.tame.kill T.coprime hp
      (layer_nilpotent _ _) hl hb)
    · rw [MonoidHom.comp_apply,hF,map_one]
      exact hφ.symm
    · rw [MonoidHom.comp_apply,hT]
      exact hτ.symm
    · intro g hg
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hw hg),map_one]
  exact DFunLike.congr_fun he

#print axioms fresh_target
end NewProof.Trunc
end
