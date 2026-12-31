module

public import NewProof.SelmerInitial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From the mixed seed to the fixed seed and integral charts

Absolute continuity and inertia tests are transported along the
chosen prolongations. All three external markings are kept, and
only the height-N coefficient ring changes its presentation.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 55000

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} (A : Setup δ J π i c)
  {Γ Place Branch : Type} [Group Γ] [TopologicalSpace Γ]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (X : Sites Γ Place Branch) (Y : Places Γ L) (S₀ : Finset Place)
  (kind : Place → PlaceKind) (a₀ : ℕ)
  (ρ : Γ →* GL n (ResidueField R)) (d : Γ →* D) (u : Γ →* ℤ_[p]ˣ)
  (joint : J = (ρ.prod (d.prod u)).range) (δinj : Function.Injective δ)
  (P : Γ →* GL n (Graded.trunc (maximalIdeal R) A.N))
  (lc : IsLocallyConstant P) (hd : Continuous d) (hu : Continuous u)
  (res : ∀ g, GeneralLinearGroup.map (Graded.res (maximalIdeal R) A.positive) (P g) = ρ g)
  (det : ∀ g, GeneralLinearGroup.det (P g) =
    Units.map (Graded.proj (maximalIdeal R) A.N).toMonoidHom (δ (d g)))
  (full : (Graded.joint ρ (δ.comp d) u).map P = Graded.gamma (Graded.layerIdeal (maximalIdeal R) A.N) 1)

namespace Read

def matrix := (change A.target.irred.maximalIdeal_eq).comp P

include res in
omit [TopologicalSpace Γ] in
theorem residual (g : Γ) :
    GeneralLinearGroup.map (small A.target.irred A.positive) (matrix A P g) = ρ g :=
  (small_max A.target.irred A.positive (P g)).trans (res g)

include full δinj in
omit [TopologicalSpace Γ] in
theorem image (B : GL n (Coeff π A.N))
    (hb : GeneralLinearGroup.map (small A.target.irred A.positive) B = 1)
    (hdet : GeneralLinearGroup.det B = 1) :
    ∃ g, matrix A P g = B ∧ d g = 1 ∧ u g = 1 := by
  obtain ⟨B,rfl⟩ := onto A.target.irred.maximalIdeal_eq B
  rw [small_max A.target.irred A.positive B] at hb
  have h : B ∈ Graded.gamma (Graded.layerIdeal (maximalIdeal R) A.N) 1 := by
    rw [Graded.layer_gamma _ A.positive]
    exact ⟨hb,det_one _ B hdet⟩
  rw [← full] at h
  obtain ⟨g,⟨⟨_,hg⟩,hu⟩,hP⟩ := h
  have label : δ (d g) = 1 := hg
  exact ⟨g,congrArg (change A.target.irred.maximalIdeal_eq) hP,
    δinj (label.trans (map_one δ).symm),hu⟩

def source : A.Source Γ where
  seed := {
    irred := A.target.irred
    pos := A.positive
    P := matrix A P
    d := d
    u := u
    det := fun g => Read.det A.target.irred.maximalIdeal_eq (P g) _ (det g)
    joint := by
      have h : (GeneralLinearGroup.map (small A.target.irred A.positive)).comp (matrix A P) = ρ :=
        MonoidHom.ext (residual A ρ P res)
      rw [h]
      exact joint
    full := image A ρ d u δinj P full
  }
  lc := lc.comp (change A.target.irred.maximalIdeal_eq)
  hd := hd
  hu := hu

theorem support {E : Type} [Group E] (f : Γ →* E) (sp : X.Supported S₀ f)
    (outside : ∀ v ∉ S₀, ∀ x ∈ Y.inertia v, ∃ b, X.prime b = v ∧
      ∃ g, g * Y.loc v x * g⁻¹ ∈ X.inertia b) : Y.Supported S₀ f := by
  intro v hv x hx
  obtain ⟨b,e,g,hg⟩ := outside v hv x hx
  have h := sp b (e.symm ▸ hv) _ hg
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one] at h
  exact mul_left_cancel (h.trans (mul_one (f g)).symm)

end Read

include joint δinj lc hd hu res det full in
theorem seed_bridge
    (sp : X.Supported S₀ P) (sd : X.Supported S₀ d) (su : X.Supported S₀ u)
    (outside : ∀ v ∉ S₀, ∀ x ∈ Y.inertia v, ∃ b, X.prime b = v ∧
      ∃ g, g * Y.loc v x * g⁻¹ ∈ X.inertia b)
    (maps : ∀ b, ∃ g, ∃ f : L (X.prime b) →* X.decomp b,
      Function.Surjective f ∧ Continuous f ∧ ∀ x, (f x).val = g * Y.loc (X.prime b) x * g⁻¹)
    (charts : ∀ v ∈ S₀, ∃ b, X.prime b = v ∧ ∃ U : X.decomp b →* GL n R,
      Mixed.LocalLift (X.decomp b) P (δ.comp d) U ∧ ∃ a ≤ a₀,
        Nonempty (Local.Family π (2*A.W-1) a ((kind v).rank (Fintype.card n ^ 2 - 1)) U)) :
    ∃ F : A.FixedSeed Y S₀, F.residual = ρ ∧ F.data.seed.d = d ∧ F.data.seed.u = u ∧
      ∀ v ∈ S₀, Nonempty (F.Chart kind a₀ v) := by
  let data := Read.source A ρ d u joint δinj P lc hd hu res det full
  have supp : Y.Supported S₀ data.seed.P := by
    intro v hv x hx
    change Read.change _ (P (Y.loc v x)) = 1
    rw [Read.support X Y S₀ P sp outside v hv x hx,map_one]
  let F : A.FixedSeed Y S₀ := ⟨data,supp,Read.support X Y S₀ d sd outside,
    Read.support X Y S₀ u su outside⟩
  refine ⟨F,MonoidHom.ext (Read.residual A ρ P res),rfl,rfl,?_⟩
  intro v hv
  obtain ⟨b,e,U,mark,a,ha,⟨V⟩⟩ := charts v hv
  subst v
  obtain ⟨g,f,fs,fc,eq⟩ := maps b
  refine ⟨g,U.comp f,a,ha,V.pull f fs fc A.target.irred.ne_zero,?_,?_⟩
  · intro z
    change Read.change _ (P (g * Y.loc (X.prime b) z * g⁻¹)) =
      GeneralLinearGroup.map (principalAdicMk π A.N) (U (f z))
    rw [← eq z,← (mark.1 (f z)).1]
    exact Read.proj A.target.irred.maximalIdeal_eq A.N _
  · intro z
    change GeneralLinearGroup.det (U (f z)) = δ (d (g * Y.loc (X.prime b) z * g⁻¹))
    rw [← eq z]
    exact (mark.1 (f z)).2

#print axioms Read.source
#print axioms seed_bridge
end NewProof.Selmer.Triples.Setup
