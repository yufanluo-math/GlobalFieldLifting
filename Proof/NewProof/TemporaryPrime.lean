module

public import NewProof.TemporaryVariations
public import NewProof.TemporaryDual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Assembly of the marked inertia tests for the full joint image
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia Diagonal
variable {R ι G P B Γ J L H E : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [Group J] [CommRing H] [CommGroup E]
    {X : Sites G P B} {r : B} {I : Ideal R} {p w m : ℕ} {z : Rˣ} {mark : ι → B}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p} {D : G →* J}
    {Q : Γ →* GL ι (trunc I w)} [Module (ZMod p) (T ι I w)]
    {t : L → B} {U : ∀ i, X.decomp (t i) →* GL ι R}

theorem pivot_marker (i : ι) (z : Rˣ) : Trunc.pivot i z = marker i z := by
  apply Units.ext
  rw [Trunc.pivot_val,marker_val (t:=z.val-1) (by rw [add_comm,sub_add_cancel])]

theorem revert_conj (e : trunc I w ≃+* H) (hm : w ≤ m) (q : trunc I m →+* H)
    (he : e.toRingHom.comp (red I hm) = q) (C : GL ι R) (d : sl ι H) :
    fromSL e.symm.toRingHom
      (slConj (GeneralLinearGroup.map q (GeneralLinearGroup.map (proj I m) C)) d) =
      traceZeroConjugation (GeneralLinearGroup.map (proj I w) C) (fromSL e.symm.toRingHom d) := by
  rw [from_conj,← he]
  exact congrArg (fun A => traceZeroConjugation A (fromSL e.symm.toRingHom d))
    (cancel_GL e (GeneralLinearGroup.map (proj I w) C))

variable [Fintype L] [DecidableEq P] [Fact p.Prime]
    {A : J →* GL ι (trunc I m)} {δ : G →* Rˣ} {ε : G →* E}
    {EJ : J →* (Rˣ × E)} {η : J → Dual ι H p}

theorem prime_test {π : R} (hi : I = Ideal.span {π}) (hm : w ≤ m)
    (e : trunc I w ≃+* H) (q : trunc I m →+* H) (he : e.toRingHom.comp (red I hm) = q)
    (W : ∀ i, Choice X (t i) (U i) I mark z (χ.comp σ) inv)
    (hU : ∀ i, Mixed.LocalLift (X.decomp (t i)) (A.comp D) δ (U i))
    (hE : ∀ g, EJ (D g) = (δ g,ε g)) (hε : ∀ j, ε (X.τ (mark j)) = 1)
    (hQ : ∀ g, Q (σ g) = GeneralLinearGroup.map (red I hm) (A (D g)))
    (ψ : subtests D X σ (action p Q) χ (places X t))
    (hψ : ∀ u, variation D σ (action p Q) χ inv t (spaceChange W w) u ψ = 0)
    (hη : ∀ x d, η (D x) d = ψ.val.val x (fromSL e.symm.toRingHom d))
    (i : L) (j : ι) (hij : t i = mark j) :
    AtPrime A EJ (proj I m π) (Units.map (proj I m).toMonoidHom z) (z,1) q η j := by
  obtain ⟨hC,hτ,_⟩ := (W i).active j hij
  have hu := (hU i).1 (Mixed.localTame X (t i))
  have hdet : δ (X.τ (t i)) = z := by
    have e := hu.2.symm
    rw [hτ,map_mul,map_mul,map_inv,Trunc.pivot_det,mul_comm _ z,
      mul_assoc,mul_inv_cancel,mul_one] at e
    exact e
  have hq (l) (x : X.decomp (t l)) :
      Q (σ x) = GeneralLinearGroup.map (proj I w) (U l x) := by
    rw [hQ,show A (D x) = GeneralLinearGroup.map (proj I m) (U l x) from ((hU l).1 x).1.symm]
    rfl
  refine ⟨D (X.τ (t i)),GeneralLinearGroup.map (proj I m) (W i).C,?_,?_,?_,?_⟩
  · exact depth_map (by rw [hi,Ideal.map_span,Set.image_singleton]) hC
  · have e := hu.1.symm
    rw [hτ,map_mul,map_mul,map_inv,pivot_marker,marker_map] at e
    exact e
  · rw [hE,hdet,hij,hε]
  · intro d hd
    rw [hη,revert_conj e hm q he]
    exact test_zero W hq ψ hψ i j hij
      ⟨fromSL e.symm.toRingHom d,from_diag e.symm.toRingHom hd⟩

#print axioms prime_test
end NewProof.Temporary
end
