module

public import NewProof.TemporaryUnramified
public import NewProof.TemporaryLocal
public import NewProof.DiagonalTarget
public import NewProof.DiagonalKummer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Unramified changes of individual local diagonal Frobenii

The variation uses all diagonal trace-zero matrices, including possible
scalar directions in residue characteristic dividing the rank.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia
variable {R ι G P B : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
    {π : R} {I : Ideal R} {p a w : ℕ}

omit [DecidableEq ι] in
def directions (ι : Type) [Fintype ι] (I : Ideal R) (w : ℕ) : AddSubgroup (T ι I w) where
  carrier := {d | ∀ i j, i ≠ j → d.val i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy i j e
    change x.val i j + y.val i j = 0
    rw [hx _ _ e,hy _ _ e,add_zero]
  neg_mem' := by
    intro x hx i j e
    change -x.val i j = 0
    rw [hx _ _ e,neg_zero]

/-- The scalar local field statements use the actual cyclotomic action.
At these old primes we do not need splitting at the width quotient. -/
structure ScalarFacts (X : Sites G P B) (r : B) (χ : G →* (ZMod p)ˣ)
    (inv : Invariants X p) (u : X.decomp r → ZMod p) : Prop where
  free : UnramifiedFree X r
  frob : u (Mixed.localFrob X r) = 1
  unram : ∀ x : X.decomp r, (x:G) ∈ X.inertia r → u x = 0
  kum : ∃ (E : Type) (_ : CommGroup E), Nonempty (Diagonal.Kummer E (Mixed.localTame X r)
    (χ.comp (X.decomp r).subtype) u (inv r))

def placeChange [Module (ZMod p) (T ι I w)] (C : GL ι R) (u : X.decomp r → ZMod p) :
    directions ι I w →+ (X.decomp r → T ι I w) where
  toFun d x := u x • traceZeroConjugation (GeneralLinearGroup.map (proj I w) C) d.val
  map_zero' := by ext x; simp
  map_add' := by intro x y; funext g; simp [smul_add]

variable [IsDomain R] (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)

theorem matrix_diagonal (d : directions ι I w) :
    Diag ((matrixKernel ι hI hπ hw).inc d.val) := by
  subst I
  apply (diag_iff _).mpr
  intro i j e
  change (1 + principalMatrixShift π a w d.val.val) i j = 0
  rw [Matrix.add_apply,Matrix.one_apply_ne e,zero_add]
  change principalAdicShift π a w (d.val.val i j) = 0
  rw [d.property i j e,map_zero]

variable [IsLocalRing R] [IsAdicComplete I R] [∀ n, Finite (trunc I n)]
    [Module (ZMod p) (T ι I w)] {χ : G →* (ZMod p)ˣ} {inv : Invariants X p}
    {u : X.decomp r → ZMod p}

theorem realize_direction (i : ι) (hI' : I ≠ ⊤) (ha : 1 ≤ a)
    (fr : ScalarFacts X r χ inv u) (d : directions ι I w) :
    ∃ V : X.decomp r →* GL ι R,
      (∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (V x))) ∧
      (∀ x : X.decomp r, (x:G) ∈ X.inertia r → V x = 1) ∧
      (∀ x, GeneralLinearGroup.det (V x) = 1) ∧ (∀ x, Diag (V x)) ∧
      V (Mixed.localFrob X r) ∈ gamma I a ∧
      ∀ x, GeneralLinearGroup.map (proj I (a+w)) (V x) =
        (matrixKernel ι hI hπ hw).inc (u x • d.val) := by
  let K := matrixKernel ι hI hπ hw
  obtain ⟨F,hF,eF,hzero⟩ := Mixed.lift_gamma i hI' (by omega : 1 ≤ a+w)
    (Nat.le_add_right a w) (K.mem d.val)
  have hf := (diag_iff F).mpr fun i j e =>
    hzero i j ((diag_iff _).mp (matrix_diagonal hI hπ hw d) i j e)
  obtain ⟨V,hc,hu,hφ,hd,hg⟩ := unramified_diagonal I fr.free hf (mem_gamma.mp hF).2
  refine ⟨V,hc,hu,hd,hg,by rw [hφ]; exact hF,?_⟩
  obtain ⟨E,_,⟨hk⟩⟩ := fr.kum
  let f : X.decomp r →* GL ι (trunc I (a+w)) :=
    MonoidHom.mk' (fun x => K.inc (u x • d.val)) (by intro x y; rw [hk.unram,add_smul,K.add])
  let q := GeneralLinearGroup.map (n:=ι) (proj I (a+w))
  have eq : q.comp V = f := by
    apply fr.free.unique _ _ _ (hc _) (hk.ulc.comp (fun c => K.inc (c • d.val)))
    · intro x hx
      rw [MonoidHom.comp_apply,hu x hx,map_one]
    · intro x hx
      change K.inc (u x • d.val) = 1
      rw [fr.unram _ hx,zero_smul,K.zero]
    · change GeneralLinearGroup.map (proj I (a+w)) (V (Mixed.localFrob X r)) =
        K.inc (u (Mixed.localFrob X r) • d.val)
      rw [hφ,eF,fr.frob,one_smul]
  exact DFunLike.congr_fun eq

#print axioms realize_direction
end NewProof.Temporary
end
