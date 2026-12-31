module

public import NewProof.TemporaryDetection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# All old local targets in the shortened pullback

The unchanged integral targets give the full local sections. After
simultaneous cancellation the new integral targets give local lifts for
the short problem, together with a proof of retention under any final
conjugations by the finite embedding kernel.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia
variable {R ι G P B Γ J L : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [Group J]
    {X : Sites G P B} {I : Ideal R} {p w m a : ℕ} {z : Rˣ} {mark : ι → B}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p} {D : G →* J}
    {Q : Γ →* GL ι (trunc I w)} [Module (ZMod p) (T ι I w)]
    {t : L → B} {U : ∀ i, X.decomp (t i) →* GL ι R}
    [Fintype L] [DecidableEq P] [Fact p.Prime]
    {A : J →* GL ι (trunc I m)} {δ : J →* Rˣ} {π : R}
    [IsDomain R] [IsLocalRing R] [IsAdicComplete I R] [∀ n, Finite (trunc I n)]
    [IsTopologicalGroup G]

namespace fiber
variable {s : G → fiber A δ le_rfl w} (ha : a ≤ m)
    (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)

/-- Both the vanishing on inflated tests and the exact old local targets
are conclusions. Only the detection implication is supplied here. -/
theorem old (hI' : I ≠ ⊤) (ha' : 1 ≤ a)
    (hs : SectionAt X (pr A δ le_rfl w) D (places X t) s)
    (hl : IsLocallyConstant D)
    (hQ : ∀ g, GeneralLinearGroup.map (red I (hw.trans ha)) (A (D g)) = Q (σ g))
    (hσ : IsLocallyConstant (σ : G → Γ)) (sup : X.Supported (places X t) σ)
    (hinv : ∀ i, KillsBoundaries X σ χ inv (t i))
    (tr : CompactTrace X σ (action p Q) χ inv t)
    (hU : ∀ i, Mixed.LocalLift (X.decomp (t i)) (A.comp D) (δ.comp D) (U i))
    (W : ∀ i, Choice X (t i) (U i) I mark z (χ.comp σ) inv)
    (orth : ∀ ψ : subtests D X σ (action p Q) χ (places X t),
      (∀ u, variation D σ (action p Q) χ inv t (spaceChange W w) u ψ = 0) →
      Killed σ (action p Q) χ (fun v => proj I w (π^(m-a)) • v) ψ.val.val) :
    ∃ d' : ∀ i, LocalLift X (pr A δ ha w) D (t i),
      (∀ ψ, Inflated D ψ.val →
        tr.pair _ _ (actual_cone (acts ha hI hπ hw p δ hQ) (short_section ha hs) d') ψ = 0) ∧
      ∀ (F : G →* fiber A δ ha w) i,
        (∃ k ∈ (pr A δ ha w).ker, ∀ x : X.decomp (t i), F x = k * (d' i).hom x * k⁻¹) →
        Mixed.Retains X (t i) (U i) ((mat A δ ha w).comp F) (δ.comp D) a mark z := by
  choose d hd using fun i => full_local hl (hU i) w
  obtain ⟨u,hu⟩ := cancel ha hI hπ hw hs d hQ hσ sup hinv tr (spaceChange W w) orth
  choose V hV hmark hchange hrest using fun i => (W i).realize hI hπ hw hI' ha' (hU i).2 (u i)
  choose d' changes hd' using fun i =>
    changed_local ha hI hπ hw hl (hU i) (d i) (hd i) (hV i)
  refine ⟨d',hu d' changes,fun F i h => ⟨V i,?_,hmark i,hchange i,hrest i⟩⟩
  exact extract_old ha (hd' i) (fun x => ((hV i).det x).trans ((hU i).1 x).2) (hV i).lc h

#print axioms old
end fiber
end NewProof.Temporary
end
