module

public import NewProof.TemporaryFrames
public import NewProof.TemporaryOld
public import NewProof.InertiaLemma

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Applying the paired-prime lemma to the actual matrix pullback

The resulting global homomorphism is projected to its matrix entry,
recovering the measured signed inertia and only the lower-height
Frobenius condition at each temporary prime.
-/
noncomputable section
namespace NewProof.Temporary.fiber
open Matrix Graded LiftingAudit Inertia Finset
variable {R ι G P B Γ J D L : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [Group J] [CommGroup D]
    {X : Sites G P B} {I : Ideal R} {p w m a n ℓ : ℕ} {z : Rˣ} {mark : ι → B}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p} {β : G →* J}
    {Q : Γ →* GL ι (trunc I w)} [Module (ZMod p) (T ι I w)]
    {t : L → B} {U : ∀ i, X.decomp (t i) →* GL ι R}
    [Fintype L] [DecidableEq P] [Fact p.Prime]
    {A : J →* GL ι (trunc I m)} {δ : J →* Rˣ} {π : R}
    [IsDomain R] [IsLocalRing R] [∀ n, Finite (trunc I n)]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Finite J]
    {s : G → fiber A δ le_rfl w} {δ₀ : G →* D} {ε : G →* (trunc I ℓ)ˣ}
    {i j : ι} {q : R} {Y₀ : SpecialLinearGroup ι R}

theorem lift (ha : a ≤ m) (han : a ≤ n) (len : a+w = n)
    (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a) (hw' : 1 ≤ w)
    (hij : i ≠ j) (ar : Inputs X σ (action p Q) χ inv (places X t)) (dt : X.Distinct t)
    (hβ : IsLocallyConstant β) (sup : X.Supported (places X t) β)
    (le : β.ker ≤ σ.ker)
    (hδ : ∀ x, δ (β x) = 1 → δ₀ x = 1)
    (hε : ∀ x y, β x = β y → ε x = ε y)
    (hQ : ∀ g, GeneralLinearGroup.map (red I (hw.trans ha)) (A (β g)) = Q (σ g))
    (hs : SectionAt X (pr A δ le_rfl w) β (places X t) s)
    (tr : CompactTrace X σ (action p Q) χ inv t)
    (d : ∀ i, LocalLift X (pr A δ ha w) β (t i))
    (ann : ∀ ψ, Inflated β ψ.val →
      tr.pair _ _ (actual_cone (acts ha hI hπ hw p δ hQ) (short_section ha hs) d) ψ = 0)
    (ret : ∀ (F : G →* fiber A δ ha w) i,
      (∃ k ∈ (pr A δ ha w).ker, ∀ x : X.decomp (t i), F x = k * (d i).hom x * k⁻¹) →
      Mixed.Retains X (t i) (U i) ((mat A δ ha w).comp F) (δ.comp β) a mark z)
    (presc : ∀ V : GL ι R, ∃ x, σ x = 1 ∧ δ (β x) = 1 ∧ (ε x).val = proj I ℓ q ∧
      A (β x) = GeneralLinearGroup.map (proj I m) (Mixed.frame V Y₀)) :
    ∃ (Λ : Type) (_ : Fintype Λ) (b : Λ → B) (F : G →* GL ι (trunc I n)),
      X.Distinct b ∧ X.Avoids b (places X t) ∧
      IsLocallyConstant F ∧ X.Supported (places X t ∪ places X b) F ∧
      Mixed.Agree ha han (A.comp β) F ∧
      (∀ x, GeneralLinearGroup.det (F x) = Units.map (proj I n).toMonoidHom (δ (β x))) ∧
      (∀ l, X.Split σ.ker (b l) ∧ Mixed.TemporaryAt X (b l) han F δ₀ ε hij π q w Y₀) ∧
      ∀ i, Mixed.Retains X (t i) (U i) F (δ.comp β) a mark z := by
  subst n
  classical
  obtain ⟨Λ,fin,V,span⟩ := finite_vectors (I:=I) (w:=w) p hij
  choose g hg using fun l => presc (V l)
  obtain ⟨b,F,dist,out,lc,un,projF,conj,aux⟩ :=
    lemma_5_1 ar dt hβ sup le (acts ha hI hπ hw p δ hQ) (short_section ha hs) d tr ann
      (fun l => vector I w hij (V l)) span (fun l => β (g l))
      (fun i => ⟨g i,(hg i).1,rfl⟩) ∅
  let A' := (mat A δ ha w).comp F
  have agree : Mixed.Agree ha han (A.comp β) A' := by
    intro x
    rw [MonoidHom.comp_apply,← projF x]
    exact (eq (F x)).symm
  refine ⟨Λ ⊕ Λ,inferInstance,b,A',dist,fun l h => out l (mem_union_left _ h),
    lc.comp (mat A δ ha w),?_,agree,?_,?_,fun i => ret F i (conj i)⟩
  · intro y hy x hx
    rw [show A' x = mat A δ ha w (F x) from rfl,un _ hy x hx,map_one]
  · intro x
    rw [show A' x = mat A δ ha w (F x) from rfl,det,projF]
  · intro l
    obtain ⟨sp,hφ,hτ⟩ := aux l
    have hφ' : β (X.φ (b l)) = β (both g l) := hφ.trans (by cases l <;> rfl)
    have h₁ : δ (β (both g l)) = 1 ∧ (ε (both g l)).val = proj I ℓ q ∧
        A (β (both g l)) = GeneralLinearGroup.map (proj I m) (Mixed.frame (both V l) Y₀) := by
      cases l with
      | inl k => exact (hg k).2
      | inr k => exact (hg k).2
    obtain ⟨y,hy,he⟩ := signed_vector hI hπ hw hij V l
    refine ⟨sp,hδ _ (by rw [hφ',h₁.1]),(congrArg Units.val (hε _ _ hφ')).trans h₁.2.1,
      both V l,0,y,hw',hy,?_,?_⟩
    · rw [show A' _ = mat A δ ha w (F (X.τ (b l))) from rfl,hτ,mat_inc]
      exact he
    · rw [← agree,MonoidHom.comp_apply,hφ',h₁.2.2]; rfl

#print axioms lift
end NewProof.Temporary.fiber
end
