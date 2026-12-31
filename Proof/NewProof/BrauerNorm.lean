module

public import NewProof.BrauerLifts
public import NewProof.CharacterSeparation
public import NewProof.MovingCycle

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The norm constraint follows from reciprocity and the tame relation,
without any assumption on the shape of a self-Frobenius value. -/
noncomputable section
namespace NewProof.Moving
variable {G P B Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [Fintype Γ] [LinearOrder Γ] {m p : ℕ} [NeZero m]
  {X : Sites G P B} {χ : Γ →* (ZMod m)ˣ} {σ : G →* Γ}
  {S : Finset P} {d : G → Row Γ (ZMod m)}
set_option linter.unusedSectionVars false

/-- Local information at primes other than the new prime. The second
alternative is for the prime removed in Lemma 5.2. It never occurs in
the initial construction of Lemma 5.3. -/
def Harmless (X : Sites G P B) (σ : G →* Γ) (S : Finset P)
    (d : G → Row Γ (ZMod m)) (t : B) : Prop :=
  (∃ w, ∀ g ∈ X.decomp t, d g = reg (σ g) w - w) ∨
  (X.Split σ.ker t ∧ ∀ g ∈ X.decomp t, ∃ a : ZMod m, d g = a • atom 1) ∨
  (X.prime t ∉ S ∧ (∀ g ∈ X.inertia t, σ g = 1) ∧ (∀ g ∈ X.inertia t, d g = 0))

theorem norm_of_reciprocity
    (cover : Function.Surjective X.prime)
    (br : BrauerInput X (χ.comp σ) S)
    (hs : IsLocallyConstant (σ : G → Γ)) (hd : Crossed σ d)
    (r : B) (spl : X.Split σ.ker r) (hin : d (X.τ r) = atom 1)
    (k : ℕ) (hm : m = p ^ k) (q : ℕ) (hq : ∃ a, q = 1 + m*a)
    (tame : TameRelation X p r q)
    (outside : ∀ t, X.prime t ≠ X.prime r →
      ∃ u, X.prime u = X.prime t ∧ Harmless X σ S d u) :
    ∃ C : Row Γ (ZMod m), ∃ a : ZMod m, d (X.φ r) = C + dagger χ C + a • atom 1 := by
  apply norm_decomposition m
  intro ℓ h hn
  have hb := compatible_beta χ ℓ h hn
  apply last_vanishes ℓ h hn hd r spl hin k hm q hq tame
  have hc := defect_cocycle hb hs hd
  apply br.at_last hc
  intro v hv
  obtain ⟨t,rfl⟩ := cover v
  obtain ⟨u,hu,good⟩ := outside t hv
  rw [← hu]
  rcases good with ⟨w,hw⟩ | ⟨su,line⟩ | ⟨hr,un,du⟩
  · exact (br.localZero _ hc _).mpr (at_coboundary hb hs u w hw)
  · exact (br.localZero _ hc _).mpr (at_identity_line hb u su line)
  · exact defect_unramified br hb hs hd u hr un du

#print axioms norm_of_reciprocity
end NewProof.Moving
end
