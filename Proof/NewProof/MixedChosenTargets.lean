module

public import NewProof.TemporaryTargets
public import NewProof.MixedExactPairs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Carry the prescribed basis at each marked diagonal prime. In
particular, a repeated eigenvalue does not authorize choosing a new
basis in its eigenspace during the step. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix NewProof.Trunc Temporary
variable {G P B R ι : Type} [Group G] [TopologicalSpace G] [CommRing R]
  [Fintype ι] [DecidableEq ι] {X : Sites G P B} {I : Ideal R} {b : B}
  {z : Rˣ} {p q m n : ℕ} {U : X.decomp b →* GL ι R}

def PairIn (C : GL ι R) (X : Sites G P B) (b : B) (I : Ideal R) (i : ι) (z : Rˣ)
    (U : X.decomp b →* GL ι R) : Prop :=
  C ∈ principal (ι:=ι) I 1 ∧ U (localTame X b) = C * pivot i z * C⁻¹ ∧
    Diag (C⁻¹ * U (localFrob X b) * C)


def ImageIn (C : GL ι R) (X : Sites G P B) (b : B) (I : Ideal R) (i : ι) (z : Rˣ)
    (U : X.decomp b →* GL ι R) : Prop :=
  C ∈ principal I 1 ∧ U (localTame X b) = C * pivot i z * C⁻¹ ∧
    ∀ g, Diag (C⁻¹ * U g * C)

variable [IsAdicComplete I R] [∀ n, Finite (trunc I n)]

theorem PairIn.image {C : GL ι R} [IsDomain R] {i : ι} (pair : PairIn C X b I i z U)
    (T : PrimeData X b p q) (hp : (p:R) ∈ I) (hz : z.val ≠ 1)
    (hc : ∀ n, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I n) (U g)))
    (hr : ∀ g : X.decomp b, (g:G) ∈ X.inertia b →
      GeneralLinearGroup.map (Ideal.Quotient.mk I) (U g) = 1) :
    ImageIn C X b I i z U := by
  obtain ⟨hC,hτ,hφ⟩ := pair
  have hw := T.kill_inertia hp hc hr
  refine ⟨hC,hτ,fun g => pivot_commutes_iff hz _ ?_⟩
  intro l
  have hD : Diag (pivot l z) := Bootstrap.Parameters.pivot_diagonal l z
  have ht : Diag (C⁻¹ * U (localTame X b) * C) := by
    rw [hτ,show C⁻¹ * (C * pivot i z * C⁻¹) * C = pivot i z by group]
    exact Bootstrap.Parameters.pivot_diagonal _ _
  have central (x) (hx : Diag (C⁻¹ * U x * C)) : Commute (C * pivot l z * C⁻¹) (U x) := by
    have hm := (hD.commute hx).conj C
    rwa [show C * (C⁻¹ * U x * C) * C⁻¹ = U x by group] at hm
  have he := (T.central hw hc _ (central _ hφ) (central _ ht) g).conj C⁻¹
  rwa [inv_inv,show C⁻¹ * (C * pivot l z * C⁻¹) * C = pivot l z by group] at he

def ChangeIn (C : GL ι R) (X : Sites G P B) (b : B) (I : Ideal R) (a : ℕ) (i : ι)
    (z : Rˣ) (U V : X.decomp b →* GL ι R) : Prop :=
  C ∈ principal (ι:=ι) I 1 ∧
    U (localTame X b) = C * Trunc.pivot i z * C⁻¹ ∧
    (∀ g, ∃ d, (C⁻¹ * U g * C).val = diagonal d) ∧
    (∀ g : X.decomp b, (g : G) ∈ X.inertia b → V g = U g) ∧
    ∃ D ∈ gamma (ι:=ι) I a, (∃ d, D.val = diagonal d) ∧
      V (localFrob X b) = C * D * C⁻¹ * U (localFrob X b)

def RetainsIn (basis : ι → GL ι R) (X : Sites G P B) (b : B) (U : X.decomp b →* GL ι R)
    (A₀ : G →* GL ι (trunc I n)) (δ : G →* Rˣ) (a : ℕ) (mark : ι → B) (z : Rˣ) :=
  ∃ V : X.decomp b →* GL ι R, OldTarget X b A₀ δ a V ∧
    (∀ i, b = mark i → DiagonalTarget X b I i z V) ∧
    (∀ i, b = mark i → ChangeIn (basis i) X b I a i z U V) ∧
    (b ∉ Set.range mark → V = U)

#print axioms PairIn.image
end NewProof.Mixed

namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia
variable {R ι G P B : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
    {π : R} {I : Ideal R} {p a w : ℕ} {z : Rˣ} {mark : ι → B}
    {χ : G →* (ZMod p)ˣ} {inv : Invariants X p}
    {U V : X.decomp r →* GL ι R}


theorem choose_in (basis : ι → GL ι R) (dist : X.Distinct mark)
    (hu : ∀ i, r = mark i → Mixed.ImageIn (basis i) X r I i z U)
    (ar : ∀ i, ∃ u, ScalarFacts X (mark i) χ inv u) :
    ∃ H : Choice X r U I mark z χ inv, ∀ i, r = mark i → H.C = basis i := by
  by_cases e : r ∈ Set.range mark
  · obtain ⟨i,h⟩ := e
    obtain ⟨hc,hτ,hD⟩ := hu i h.symm
    have e' : ∃ u, ScalarFacts X r χ inv u := h ▸ ar i
    obtain ⟨u,fu⟩ := e'
    refine ⟨⟨basis i,u,?_,fun h' => (h' ⟨i,h⟩).elim⟩,?_⟩
    · intro j hj
      have hij : i = j := dist (congrArg X.prime (h.trans hj))
      subst j
      exact ⟨hc,hτ,hD,fu⟩
    · intro j hj
      exact congrArg basis (dist (congrArg X.prime (h.trans hj)))
  · exact ⟨⟨1,0,fun i hi => (e ⟨i,hi.symm⟩).elim,fun _ => rfl⟩,
      fun i hi => (e ⟨i,hi.symm⟩).elim⟩

variable [IsDomain R] (hI : I = principalAdicIdeal π) (hπ : π ≠ 0) (hw : w ≤ a)
    [Module (ZMod p) (T ι I w)] [IsLocalRing R] [IsAdicComplete I R] [∀ n, Finite (trunc I n)]

theorem Choice.realize_in (h : Choice X r U I mark z χ inv) (hI' : I ≠ ⊤) (ha : 1 ≤ a)
    (hc : ∀ n, IsLocallyConstant (fun x => GeneralLinearGroup.map (proj I n) (U x)))
    (d : directions ι I w) :
    ∃ V : X.decomp r →* GL ι R, Adjusted hI hπ hw U V (placeChange h.C h.u d) ∧
      (∀ i, r = mark i → Mixed.DiagonalTarget X r I i z V) ∧
      (∀ i, r = mark i → Mixed.ChangeIn h.C X r I a i z U V) ∧
      (r ∉ Set.range mark → V = U) := by
  by_cases e : r ∈ Set.range mark
  · obtain ⟨i,hi⟩ := e
    obtain ⟨hC,_,hD,fr⟩ := h.active i hi.symm
    obtain ⟨V,hv,hτ,hd,hvD,hdeep,he⟩ := realize_direction hI hπ hw i hI' ha fr d
    obtain ⟨Z,hz,hzD⟩ := adjusted_product h.C hD hvD
    refine ⟨Z,⟨?_,?_,?_⟩,?_,?_,fun h' => (h' ⟨i,hi⟩).elim⟩
    · intro x
      rw [hz,map_mul,map_mul,map_mul,map_inv,hd,mul_one,mul_inv_cancel,one_mul]
    · intro n
      let C := GeneralLinearGroup.map (proj I n) h.C
      have ez : (fun x => GeneralLinearGroup.map (proj I n) (Z x)) =
          (fun x => C * GeneralLinearGroup.map (proj I n) (V x) * C⁻¹ *
            GeneralLinearGroup.map (proj I n) (U x)) := by
        funext x
        rw [hz,map_mul,map_mul,map_mul,map_inv]
      rw [ez]
      exact Moving.lc_pair (hv n) (hc n) (fun y u => C*y*C⁻¹*u)
    · intro x
      rw [hz,map_mul,map_mul,map_mul,map_inv,he,matrixKernel_action,Mixed.layer_gl]
      exact congrArg (fun v => (matrixKernel ι hI hπ hw).inc v *
        GeneralLinearGroup.map (proj I (a+w)) (U x))
        (map_smul ((traceZeroConjugation (GeneralLinearGroup.map (proj I w) h.C)).toAddMonoidHom.toZModLinearMap p)
          (h.u x) d.val)
    · intro j hj
      refine ⟨h.C,hC,?_,hzD⟩
      rw [hz,hτ _ (X.τmem r),mul_one,mul_inv_cancel,one_mul,(h.active j hj).2.1]
    · intro j hj
      refine ⟨hC,(h.active j hj).2.1,hD,?_,_,hdeep,hvD _,hz _⟩
      intro x hx
      rw [hz,hτ x hx,mul_one,mul_inv_cancel,one_mul]
  · refine ⟨U,⟨fun _ => rfl,hc,?_⟩,fun i hi => (e ⟨i,hi.symm⟩).elim,
      fun i hi => (e ⟨i,hi.symm⟩).elim,fun _ => rfl⟩
    intro x
    have he : placeChange (I:=I) (w:=w) h.C h.u d x = 0 := by
      change h.u x • traceZeroConjugation (GeneralLinearGroup.map (proj I w) h.C) d.val = 0
      rw [h.inactive e,Pi.zero_apply,zero_smul]
    rw [he,Moving.Kernel.zero,one_mul]

#print axioms Choice.realize_in
end NewProof.Temporary
end
