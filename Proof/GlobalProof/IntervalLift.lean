module

public import GlobalProof.IntervalDual
public import GlobalProof.FrobFamilyTame

@[expose] public section


/-!
# The family at the new prime and the induction with fixed support

This is the variant of the number-field stopping argument for eigenvalue
gaps in an interval. The original proof is reused below with the target
hypothesis changed. No condition on the cardinality of the residue field
is used. The correction threshold is evaluated at the upper endpoint.
-/

/- Adapted from NewProof.SelmerTameCenter. -/
-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 9000

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} (A : IntervalSetup δ J π i c)
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {I : Subgroup H} {q : ℕ}

/-- The auxiliary prime depth, fixed before N. -/
abbrev tameDepth := AuxTame.depth (A.s + GlobalProof.FF.TameBounds.maxGap R (Fintype.card n)) (2*A.W-1)

theorem tame_center (B : Presentation I p q) (g : SpecialLinearGroup n R)
    (h : (A.s : ℕ∞) < addVal R ((q : R) - algebraMap ℤ_[p] R A.Q₀.val)) :
    ∃ (σ : H →* GL n R) (V : Local.Family π (2*A.W-1) A.tameDepth (Fintype.card n ^ 2 - 1) σ),
      σ B.φ = Mixed.frame (SpecialLinearGroup.toGL g) (A.t (q : ℤ_[p])) ∧
      σ B.τ = 1 ∧ B.P ≤ σ.ker ∧
      (∀ x, GeneralLinearGroup.det (σ x) = 1) ∧
      TameInFrame π A.W i c g V.lattice.Z B.φ B.τ := by
  have wid := A.target.width
  have hw : 0 < 2*A.W-1 := by omega
  have hs := A.target.depth.trans (Nat.sub_le _ _)
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  have hv : (A.s : ℕ∞) < addVal R (algebraMap ℤ_[p] R (q : ℤ_[p]) -
      algebraMap ℤ_[p] R A.Q₀.val) := by rw [map_natCast]; exact h
  obtain ⟨⟨x,diag,det,ratio,gap,_⟩,_⟩ := A.target.regular _ hv
  rw [map_natCast] at ratio
  have : B.P.Normal := B.normal
  obtain ⟨σ,F,φ,τ,member,image⟩ := GlobalProof.FF.TameBounds.tame_family_interval
    (t := A.s + GlobalProof.FF.TameBounds.maxGap R (Fintype.card n)) B.tame A.target.irred A.adic hp hw hs
    A.target.distinct det ratio gap (Ideal.zero_mem (IsLocalRing.maximalIdeal R))
  have phi : σ B.φ = SpecialLinearGroup.toGL (A.t (q : ℤ_[p])) := by
    rw [φ]
    exact Units.ext diag.symm
  have tau : σ B.τ = 1 := by
    rw [τ]
    apply Units.ext
    rw [AuxTame.Y_val,zero_smul,add_zero]
    rfl
  obtain ⟨prime,d⟩ := member σ F.center
  have im : TameLocal π A.W i c F.lattice.Z B.φ B.τ := (image rfl A.W (by omega)).2
  let U := SpecialLinearGroup.toGL g
  refine ⟨Local.Frame.representation U σ,F.conjugate U,?_,?_,?_,?_,im.conjugate F g⟩
  · change U * σ B.φ * U⁻¹ = _
    rw [phi]
  · change U * σ B.τ * U⁻¹ = _
    rw [tau,mul_one,mul_inv_cancel]
  · intro z hz
    change U * σ z * U⁻¹ = 1
    rw [show σ z = 1 from prime hz,mul_one,mul_inv_cancel]
  · intro z
    change GeneralLinearGroup.det (U * σ z * U⁻¹) = _
    rw [map_mul,map_mul,map_inv,d,mul_one,mul_inv_cancel]

end NewProof.Selmer.Triples.IntervalSetup
end

/- Adapted from NewProof.SelmerChooseChart. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]

private theorem rerank {R n H : Type} [CommRing R] [TopologicalSpace R] [Fintype n] [DecidableEq n]
    {π : R} [Group H] [TopologicalSpace H] {σ : H →* GL n R}
    {w d a b : ℕ} (V : Local.Family π w d a σ) (h : a = b) :
    ∃ W : Local.Family π w d b σ, W.lattice.Z = V.lattice.Z := by
  subst b
  exact ⟨V,rfl⟩

theorem chart_at (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind)
    (depth : A.tameDepth ≤ a₀) {v : Place} (hv : v ∉ S₀) (g : Γ) (u : SpecialLinearGroup n R)
    (norm : (A.s : ℕ∞) < addVal R ((B.norm v : R) - algebraMap ℤ_[p] R A.Q₀.val))
    (matrix : F.data.seed.P (g * X.loc v (B.model v hv).φ * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π A.N)
        (Mixed.frame (SpecialLinearGroup.toGL u) (A.t (B.norm v : ℤ_[p]))))
    (label : F.data.seed.d (g * X.loc v (B.model v hv).φ * g⁻¹) = 1) :
    ∃ V : F.Chart kind a₀ v, V.g = g ∧
      TameInFrame π A.W i c u V.family.lattice.Z (B.model v hv).φ (B.model v hv).τ := by
  obtain ⟨σ,V,φ,τ,ker,det,tame⟩ := A.tame_center (B.model v hv) u norm
  obtain ⟨W,eq⟩ := rerank V (b := (kind v).rank (Fintype.card n ^ 2 - 1))
    (by rw [sig.outside _ hv]; rfl)
  have mark (x : L v) : F.data.seed.P (g * X.loc v x * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π A.N) (σ x) := by
    apply (B.model v hv).compare F.data.seed.P F.data.lc (X.loc v) (X.continuous v)
      (F.matrix v hv) g (Local.modRep π A.N σ) (Local.lc_modRep A.adic A.N (W.continuous σ W.center))
    · intro z hz
      change GeneralLinearGroup.map (principalAdicMk π A.N) (σ z) = 1
      rw [show σ z = 1 from ker hz,map_one]
    · change _ = GeneralLinearGroup.map (principalAdicMk π A.N) (σ (B.model v hv).φ)
      rw [φ,matrix]
    · change GeneralLinearGroup.map (principalAdicMk π A.N) (σ (B.model v hv).τ) = 1
      rw [τ,map_one]
  have d (x : L v) : GeneralLinearGroup.det (σ x) = δ (F.data.seed.d (g * X.loc v x * g⁻¹)) := by
    rw [det,(B.model v hv).label F.data.seed.d F.label_lc (X.loc v) (X.continuous v)
      (F.det v hv) g label x,map_one]
  exact ⟨⟨g,σ,A.tameDepth,depth,W,mark,d⟩,rfl,eq.symm ▸ tame⟩

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed
end

/- Adapted from NewProof.SelmerAutomatic. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed.Cohomology
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9500
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)
  [CompactSpace Γ] [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R]

theorem can_enlarge (t : C.Tate) (depth : A.tameDepth ≤ a₀) :
    CanEnlarge (G := fun s : F.State kind a₀ => s.group) C.patch := by
  intro s r
  obtain ⟨hv,g,eq⟩ := r.frob
  have matrix : F.data.seed.P (g * X.loc r.v (B.model r.v hv).φ * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π A.N)
        (Mixed.frame (SpecialLinearGroup.toGL r.frame) (A.t (B.norm r.v : ℤ_[p]))) :=
    (congrArg s.source.seed.P eq).trans r.matrix
  have label : F.data.seed.d (g * X.loc r.v (B.model r.v hv).φ * g⁻¹) = 1 :=
    (congrArg s.source.seed.d eq).trans r.determinant
  obtain ⟨V,e,tame⟩ := chart_at B sig depth hv g r.frame r.adicNorm matrix label
  have h : X.localMap s.S r.v V.g (B.model r.v hv).φ = r.φ := by rw [e,eq]
  let U := C.enlarge s r hv V h
  exact ⟨s.insertChart V,U,C.retain t s r hv V h,⟨U.added (C.realization (s.insertChart V))
    (C.newLocal t s r hv V h) (C.fresh s r hv V h tame)⟩⟩

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed.Cohomology
end

/- Adapted from NewProof.SelmerInitial. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  {I : Ideal R} {π : R} {N : ℕ}

namespace Read

def change (h : I = Ideal.span {π}) :
    GL n (Graded.trunc I N) →* GL n (Coeff π N) := by
  subst I
  exact MonoidHom.id _

lemma onto (h : I = Ideal.span {π}) :
    Function.Surjective (change (n := n) (N := N) h) := by
  subst I
  exact Function.surjective_id

lemma proj (h : I = Ideal.span {π}) (N : ℕ) (x : GL n R) :
    change h (GeneralLinearGroup.map (Graded.proj I N) x) =
      GeneralLinearGroup.map (principalAdicMk π N) x := by
  subst I
  rfl

lemma det (h : I = Ideal.span {π}) (x : GL n (Graded.trunc I N)) (d : Rˣ)
    (he : GeneralLinearGroup.det x = Units.map (Graded.proj I N).toMonoidHom d) :
    GeneralLinearGroup.det (change h x) = Units.map (principalAdicMk π N).toMonoidHom d := by
  subst I
  exact he

lemma det_one (h : I = Ideal.span {π}) (x : GL n (Graded.trunc I N))
    (he : GeneralLinearGroup.det (change h x) = 1) : GeneralLinearGroup.det x = 1 := by
  subst I
  exact he

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma small_eq (h : I = Ideal.span {π}) (hπ : Irreducible π) (pos : 1 ≤ N)
    (r : Graded.trunc I N →+* ResidueField R)
    (hr : ∀ x, r (Graded.proj I N x) = residue R x)
    (x : GL n (Graded.trunc I N)) :
    GeneralLinearGroup.map (small hπ pos) (change h x) = GeneralLinearGroup.map r x := by
  subst I
  have eq : small hπ pos = r := by
    apply RingHom.ext
    intro y
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (hr y).symm
  rw [eq]
  rfl

lemma small_max (hπ : Irreducible π) (pos : 1 ≤ N) (x : GL n (Graded.trunc (maximalIdeal R) N)) :
    GeneralLinearGroup.map (small hπ pos) (change hπ.maximalIdeal_eq x) =
      GeneralLinearGroup.map (Graded.res (maximalIdeal R) pos) x :=
  small_eq _ hπ pos _ (fun _ => rfl) x

end Read

variable {D : Type} [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ}
  [Fact p.Prime] [Algebra ℤ_[p] R] [Group D] [TopologicalSpace R] [TopologicalSpace D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ : Finset Place}

theorem positive (A : IntervalSetup δ J π i c) : 1 ≤ A.N := by
  have := A.target.width
  have := A.size
  omega

namespace FixedSeed
abbrev residual (F : A.FixedSeed X S₀) : Γ →* GL n (ResidueField R) :=
  (GeneralLinearGroup.map (small A.target.irred F.data.seed.pos)).comp F.data.seed.P
end FixedSeed

end NewProof.Selmer.Triples.IntervalSetup
end

/- Adapted from NewProof.SelmerAbsoluteLift. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed
open Matrix LiftingAudit IsLocalRing NewProof.Window
open scoped NewProof.Window
set_option maxRecDepth 9500
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)
  [CompactSpace Γ] [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R] [Finite D]

theorem lift (t : C.Tate) (depth : A.tameDepth ≤ a₀)
    (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1)) (s : F.State kind a₀) :
    ∃ s' : F.State kind a₀, s.S ⊆ s'.S ∧
      (s'.S.card - s.S.card) * (A.W - 2*A.C) + len R (C.patch s').Y ≤ len R (C.patch s).Y ∧
      ∃ ρ : Γ →* GL n R, Continuous ρ ∧ X.Supported s'.S ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = δ (F.data.seed.d g)) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = F.residual g) ∧
        (∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
          GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
            red π (show j ≤ A.N by omega) (F.data.seed.P g)) ∧
        ∀ (v : s'.S) j, ∃ σ ∈ (s'.chart v v.property).family.members, ∀ x,
          GeneralLinearGroup.map (principalAdicMk π j)
            (ρ (s'.frame v * X.loc v x * (s'.frame v)⁻¹)) =
          GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  obtain ⟨b,sub,bound,ρ,hρ,det,res,hred,mark⟩ := integral (H := fun x : F.State kind a₀ => x.group)
    C.patch C.realization prec (C.can_enlarge t depth) s
  refine ⟨b,sub,bound,ρ.comp (X.proj b.S),hρ.comp (X.quotient b.S).continuous,?_,
    fun g => det (X.proj b.S g),fun g => res (X.proj b.S g),
    fun j hj g => hred j hj (X.proj b.S g),mark⟩
  intro v hv x hx
  rw [MonoidHom.comp_apply,X.kill b.S v hv x hx,map_one]

theorem from_initial (t : C.Tate) (depth : A.tameDepth ≤ a₀)
    (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (charts : ∀ v ∈ S₀, F.Chart kind a₀ v) :
    ∃ S : Finset Place, S₀ ⊆ S ∧
      (S.card - S₀.card) * (A.W - 2*A.C) ≤ len R (C.patch (State.initial charts)).Y ∧
      ∃ ρ : Γ →* GL n R, Continuous ρ ∧ X.Supported S ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = δ (F.data.seed.d g)) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = F.residual g) := by
  obtain ⟨s,sub,bound,ρ,hρ,un,det,res,_⟩ := lift C t depth prec (State.initial charts)
  exact ⟨s.S,sub,(Nat.le_add_right _ _).trans bound,ρ,hρ,un,det,res⟩

end NewProof.Selmer.Triples.IntervalSetup.FixedSeed
end

/- Adapted from NewProof.SelmerSeedBridge. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} (A : IntervalSetup δ J π i c)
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

end NewProof.Selmer.Triples.IntervalSetup
end

#print axioms NewProof.Selmer.Triples.IntervalSetup.tame_center
#print axioms NewProof.Selmer.Triples.IntervalSetup.FixedSeed.from_initial
