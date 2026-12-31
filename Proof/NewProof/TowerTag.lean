module

public import NewProof.TowerCommon
public import NewProof.TowerAnchor
public import NewProof.SelmerConjugation
public import NewProof.LocalPull

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! At a prime over p carry the analytic family through the chosen
identification of decomposition groups and the initial framing change. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Tower NewProof.Framed NewProof.Local IsLocalRing
open NumberField GroundTheory.ProfCoh NewProof.Selmer.Number NewProof.Mixed NewProof.Graded
open scoped Padic Classical
set_option maxRecDepth 5800
set_option maxHeartbeats 3800000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p r h : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {S : Finset (FinPlace K)} {Sa : Finset (Local.Place K)}
    {M : Orientation K} {j : ∀ v : FinPlace K, FinEmbedding Ω v}
    {l : ∀ w : InfinitePlace K, InfEmbedding Ω w}

def PadicTag (M : Orientation K) (p : ℕ) (π : R) : Criterion (M.sites Ω) ι R :=
  fun b σ => ∀ v, (M.sites Ω).prime b = Sum.inl v → Above p v →
    ∀ w, ∃ a ≥ w, Nonempty (Family π w a (padicRank ι v) σ)

variable [CommRing D] [IsLocalRing D] [TopologicalSpace D]

def promise (f : D →+* R) (π : R) (v : S) (σ : FinGroup v.val →* GL ι D) : Prop :=
  ∀ w, ∃ a ≥ w, Nonempty (Family π w a (padicRank ι v.val) (transportRep f σ))

omit [Fact p.Prime] in
theorem chosen_prime (M : Orientation K)
    (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
    (v : Local.Place K) : (M.sites Ω).prime (chosen j l v) = v := by cases v <;> rfl

omit [Fact p.Prime] [IsDiscreteValuationRing R] [IsLocalRing D] [TopologicalSpace D] in
theorem promised (hi : Irreducible π) (hall : ∀ v, Above p v → v ∈ S)
    (f : D →+* R) (v : Local.Place K)
    (σ : (M.sites Ω).decomp (chosen j l v) →* GL ι D)
    (tag : M.atChosen p j l (promise (ι:=ι) (S:=S) f π) v σ)
    (C : GL ι R) (V : (M.sites Ω).decomp (chosen j l v) →* GL ι R)
    (e : ∀ g, V g = C * GeneralLinearGroup.map f (σ g) * C⁻¹) :
    PadicTag M p π (chosen j l v) V := by
  intro x h hx w
  rw [chosen_prime] at h
  subst v
  let u := M.finiteEquiv x (j x) 0
  obtain ⟨a,ha,⟨F⟩⟩ := tag (hall x hx) hx w
  let F' := F.pull u.symm.toMonoidHom u.symm.surjective
    (M.continuous_finiteEquiv_symm x (j x) 0) hi.ne_zero
  have eq : V = (MulAut.conj C).toMonoidHom.comp
      ((transportRep f (σ.comp u.toMonoidHom)).comp u.symm.toMonoidHom) := by
    apply MonoidHom.ext
    intro g
    change V g = C * GeneralLinearGroup.map f (σ (u (u.symm g))) * C⁻¹
    exact (e g).trans (congrArg (fun y => C * GeneralLinearGroup.map f (σ y) * C⁻¹)
      (u.apply_symm_apply g).symm)
  exact ⟨a,ha,eq.symm ▸ (show Nonempty (Family π w a (padicRank ι x) _) from ⟨F'.conjugate C⟩)⟩

#print axioms promised
end NewProof.Number
end
