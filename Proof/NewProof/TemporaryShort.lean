module

public import NewProof.TemporaryKernel
public import NewProof.TemporaryCancellation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Shortening the actual compact errors

The matrix reduction of a full section is the short section. Its factor set
and the errors of its local lifts both transform by the scalar π^(m−a).
-/
noncomputable section
namespace NewProof.Temporary.fiber
open Matrix Graded LiftingAudit Moving Inertia
variable {R ι J G Γ P B L U : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group J] [Group G] [Group Γ] [TopologicalSpace G]
    {π : R} {I : Ideal R} {p a m w : ℕ} [IsDomain R]
    {A : J →* GL ι (trunc I m)} {δ : J →* Rˣ} (ha : a ≤ m)
    (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)
    {D : G →* J} {σ : G →* Γ} {Q : Γ →* GL ι (trunc I w)}
    {X : Sites G P B} {S : Finset P} {s : G → fiber A δ le_rfl w}
    {t : L → B} {r : B}
local notation "K₀" => kernel A δ le_rfl hI hπ (hw.trans ha)
local notation "K₁" => kernel A δ ha hI hπ hw
local notation "s₁" => (fun g => shorten A δ ha w (s g))

theorem short_factor (hs : SectionAt X (pr A δ le_rfl w) D S s) (g h : G) :
    factor K₁ s₁ g h = proj I w (π^(m-a)) • factor K₀ s g h := by
  apply (K₁).inj
  rw [← short_inc]
  exact (eq_mul_inv_of_mul_eq (factor_eq K₁ (short_section ha hs) g h)).trans
    (by rw [eq_mul_inv_of_mul_eq (factor_eq K₀ hs g h),map_mul,map_mul,map_inv])

theorem short_local (hs : SectionAt X (pr A δ le_rfl w) D S s)
    (d : LocalLift X (pr A δ le_rfl w) D r) (x : X.decomp r) :
    localDiff K₁ s₁ (short_lift ha d) x =
      proj I w (π^(m-a)) • localDiff K₀ s d x := by
  apply (K₁).inj
  rw [← short_inc,localDiff_eq K₁ (short_section ha hs),localDiff_eq K₀ hs,map_mul,map_inv]
  rfl

def Changes (d : LocalLift X (pr A δ le_rfl w) D r)
    (d' : LocalLift X (pr A δ ha w) D r) (v : X.decomp r → T ι I w) : Prop :=
  ∀ x, mat A δ ha w (d'.hom x) =
    (matrixKernel ι hI hπ hw).inc (v x) * mat A δ ha w ((short_lift ha d).hom x)

theorem local_change (hs : SectionAt X (pr A δ le_rfl w) D S s)
    {d : LocalLift X (pr A δ le_rfl w) D r}
    {d' : LocalLift X (pr A δ ha w) D r} {v : X.decomp r → T ι I w}
    (hd : Changes ha hI hπ hw d d' v) (x : X.decomp r) :
    localDiff K₁ s₁ d' x = v x + localDiff K₁ s₁ (short_lift ha d) x := by
  have he : d'.hom x = (K₁).inc (v x) * (short_lift ha d).hom x := by
    apply ext
    · rw [map_mul,mat_inc,hd x]
    · rw [map_mul,pr_inc,one_mul,d'.lift,(short_lift ha d).lift]
  apply (K₁).inj
  rw [(K₁).add,localDiff_eq K₁ (short_section ha hs),localDiff_eq K₁ (short_section ha hs),
    he,mul_assoc]

variable [Fact p.Prime] [Module (ZMod p) (T ι I w)] [AddCommGroup U]
    [DecidableEq P] [Fintype L] [IsTopologicalGroup G]
    {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p}

/-- Choose one variation simultaneously for every test inflated from the
joint quotient. Any realization having these local differences works. -/
theorem cancel (hs : SectionAt X (pr A δ le_rfl w) D (places X t) s)
    (d : ∀ i, LocalLift X (pr A δ le_rfl w) D (t i))
    (hQ : ∀ g, GeneralLinearGroup.map (red I (hw.trans ha)) (A (D g)) = Q (σ g))
    (hσ : IsLocallyConstant (σ : G → Γ)) (sup : X.Supported (places X t) σ)
    (hinv : ∀ i, KillsBoundaries X σ χ inv (t i))
    (tr : CompactTrace X σ (action p Q) χ inv t)
    (z : U →+ Locals X t (T ι I w))
    (detect : ∀ ψ : subtests D X σ (action p Q) χ (places X t),
      (∀ u, variation D σ (action p Q) χ inv t z u ψ = 0) →
      Killed σ (action p Q) χ (fun v => proj I w (π^(m-a)) • v) ψ.val.val) :
    ∃ u, ∀ (d' : ∀ i, LocalLift X (pr A δ ha w) D (t i)),
      (∀ i, Changes ha hI hπ hw (d i) (d' i) (z u i)) →
      ∀ ψ, Inflated D ψ.val →
        tr.pair _ _ (actual_cone (acts ha hI hπ hw p δ hQ) (short_section ha hs) d') ψ = 0 := by
  have z₀ := actual_cone (acts le_rfl hI hπ (hw.trans ha) p δ hQ) hs d
  have z₁ := actual_cone (acts ha hI hπ hw p δ hQ) (short_section ha hs) (fun i => short_lift ha (d i))
  obtain ⟨u,hu⟩ := simultaneous tr hσ sup hinv z₀ z₁
    (short_factor ha hI hπ hw hs) (fun i => short_local ha hI hπ hw hs (d i))
    (fun g => act_scalar p Q (σ g) _) z detect
  exact ⟨u,fun d' hd => hu _ (fun i => local_change ha hI hπ hw hs (hd i)) _⟩

#print axioms cancel
end NewProof.Temporary.fiber
end
