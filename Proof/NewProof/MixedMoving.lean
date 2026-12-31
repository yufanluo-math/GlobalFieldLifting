module

public import NewProof.MixedStability

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! From the one-prime moving lemma to simultaneous correction of all
temporary primes. The retained external coordinate χ can encode both
the full determinant and the cyclotomic coordinate at precision L. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix
open scoped commutatorElement

variable {G P B J E : Type} [Group G] [Group J] [Group E] [DecidableEq P]
variable [TopologicalSpace G] {p : ℕ} {X : Sites G P B} {K : Subgroup G}
variable {S : Finset P} {N : Subgroup E} {ρ₀ : G →* E} {χ : G →* J}

/-- The specialization of the moving lemma used in the induction.
The p+1 local values are recorded in the current lift and a fixed finite
external coordinate. The increment Δ is any source commutator product. -/
def Moving (p : ℕ) (X : Sites G P B) (K : Subgroup G) (N : Subgroup E)
    (S : Finset P) (ρ₀ : G →* E) (χ : G →* J) : Prop :=
  ∀ (s avoid : Finset P) (b : B) (ρ : G →* E), S ⊆ s → X.prime b ∉ s →
    X.Split K b → X.Supported (insert (X.prime b) s) ρ → IsLocallyConstant ρ →
    Close N ρ₀ ρ → ρ (X.τ b) ∈ N → ∀ Δ ∈ ⁅K,K⁆,
    ∃ f : ZMod (p+1) → B, X.Distinct f ∧ X.Avoids f (insert (X.prime b) s ∪ avoid) ∧
      ∃ ρ' : G →* E, X.Supported (s ∪ Finset.univ.image (X.prime ∘ f)) ρ' ∧
        IsLocallyConstant ρ' ∧ Close N ρ ρ' ∧
        (∀ c, X.prime c ∈ s → X.ConjugateAt N ρ ρ' c ∧
          (X.Split K c → X.FixedAt ρ ρ' c)) ∧
        ∀ i, X.Split K (f i) ∧ χ (X.φ (f i)) = χ (X.φ b * Δ) ∧
          ρ' (X.τ (f i)) = ρ (X.τ b) ∧ ρ' (X.φ (f i)) = ρ (X.φ b * Δ)

theorem Moving.repair {temp : B → E → E → Prop} {goal : J → E → E → Prop}
    (move : Moving p X K N S ρ₀ χ)
    (correct : ∀ (ρ : G →* E), Close N ρ₀ ρ →
      ∀ b, temp b (ρ (X.τ b)) (ρ (X.φ b)) → ρ (X.τ b) ∈ N ∧
        ∃ Δ ∈ ⁅K,K⁆, goal (χ (X.φ b * Δ)) (ρ (X.τ b)) (ρ (X.φ b * Δ))) :
    OneRepair X K N S ρ₀ temp (fun b => goal (χ (X.φ b))) := by
  intro s avoid b ρ hs hb hspl hsup hlc hcl ht
  obtain ⟨hτ,Δ,hΔ,hgoal⟩ := correct ρ hcl b ht
  obtain ⟨f,_,hf,ρ',hsup',hlc',hc',hold,hnew⟩ :=
    move s avoid b ρ hs hb hspl hsup hlc hcl hτ Δ hΔ
  refine ⟨Finset.univ.image (X.prime ∘ f),ρ',?_,hsup',hlc',hc',hold,?_⟩
  · apply Finset.disjoint_left.mpr
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact hf i
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hspl',hχ,hτ',hφ'⟩ := hnew i
    refine ⟨f i,rfl,hspl',?_⟩
    dsimp only
    rw [hχ,hτ',hφ']
    exact hgoal

section Matrices
variable {R ι C U : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [CommGroup C] [Group U]
variable {π : R} {I : Ideal R} {a w r : ℕ} {ε : G →* U} {ext : G →* C}
variable {A₀ : G →* GL ι R} {D : Subgroup G}
local notation "M" => GL ι R

/-- A temporary prime has the right inertia and external Frobenius data,
but only an approximation at depth a to the target Frobenius. -/
def Temporary (X : Sites G P B) (I : Ideal R) (a : ℕ) (ext : G →* C)
    (goal : C → M → M → Prop) (b : B) (τ φ : M) : Prop :=
  τ ∈ gamma I a ∧ ∃ t : M, goal (ext (X.φ b)) τ t ∧
    GeneralLinearGroup.det φ = GeneralLinearGroup.det t ∧ Deep I a (t.val-φ.val)

variable [IsLocalRing R] [D.Normal]
variable {goal : C → GL ι R → GL ι R → Prop}

theorem matrix_repair (i₀ : ι) (hπ : I = Ideal.span {π}) (hp : p.Prime)
    (hw : w = p^r) (hz : (p:R) ∈ I^(w+1)) (hnil : IsNilpotent I)
    (hD : D.map A₀ = gamma I 1) (hε : D ≤ ε.ker) (hd : DiagonalInertia I π A₀ ε)
    (hk : WidthKernel I w A₀ ε ≤ K) (ha : w+w ≤ a)
    (move : Moving p X K (gamma I a) S A₀ ext) :
    OneRepair X K (gamma I a) S A₀ (Temporary X I a ext goal)
      (fun b => goal (ext (X.φ b))) := by
  apply move.repair
  intro A hcl b ht
  obtain ⟨hτ,t,hgoal,hdet,he⟩ := ht
  have hpos : 1 ≤ w := hw.symm ▸ pow_pos hp.pos r
  have ha2 : 2 ≤ a := by omega
  have hfull := hcl.full i₀ ha2 hπ hnil hD hε hd
  have hdiag := hcl.diagonal ha2 hd
  have hker : WidthKernel I w A ε ≤ K := (hcl.width (by omega)).trans hk
  obtain ⟨Δ,hΔ,hval,hχ⟩ := correct_frobenius i₀ hπ hp hw hz hnil hfull hdiag hker ha hdet he
  refine ⟨hτ,Δ,hΔ,?_⟩
  rw [hχ ext,hval]
  exact hgoal

/-- Finite mixed step after introducing the temporary primes. The output
records all old conjugacies, the recovered matrix and external coordinates
at every replacement, and exact preservation of the joint congruence image. -/
theorem mixed_after_temporary (i₀ : ι) (hπ : I = Ideal.span {π}) (hp : p.Prime)
    (hw : w = p^r) (hz : (p:R) ∈ I^(w+1)) (hnil : IsNilpotent I)
    (hD : D.map A₀ = gamma I 1) (hε : D ≤ ε.ker) (hd : DiagonalInertia I π A₀ ε)
    (hk : WidthKernel I w A₀ ε ≤ K) (ha : w+w ≤ a)
    (move : Moving p X K (gamma I a) S A₀ ext)
    {Λ : Type} [Fintype Λ] (avoid : Finset P) (f : Λ → B)
    (hinj : X.Distinct f) (havoid : X.Avoids f S)
    (hsupp : X.Supported (S ∪ Finset.univ.image (X.prime ∘ f)) A₀)
    (hlc : IsLocallyConstant A₀)
    (ht : ∀ i, X.Split K (f i) ∧ Temporary X I a ext goal (f i)
      (A₀ (X.τ (f i))) (A₀ (X.φ (f i)))) :
    ∃ (S' : Finset P) (A : G →* M), S ⊆ S' ∧ X.Supported S' A ∧ IsLocallyConstant A ∧
      Close (gamma I a) A₀ A ∧ D.map A = gamma I 1 ∧
      (∀ c, X.prime c ∈ S → X.ConjugateAt (gamma I a) A₀ A c ∧
        (X.Split K c → X.FixedAt A₀ A c)) ∧
      ∀ q ∈ S', q ∉ S → q ∉ avoid ∪ Finset.univ.image (X.prime ∘ f) ∧ ∃ c : B,
        X.prime c = q ∧ X.Split K c ∧ goal (ext (X.φ c)) (A (X.τ c)) (A (X.φ c)) := by
  have hpos : 1 ≤ w := hw.symm ▸ pow_pos hp.pos r
  have hr := matrix_repair (goal:=goal) i₀ hπ hp hw hz hnil hD hε hd hk ha move
  obtain ⟨S',A,hs,hs',hl',hc,hold,hnew⟩ :=
    remove_family hr avoid f hinj havoid hsupp hlc ht
  exact ⟨S',A,hs,hs',hl',hc,hc.joint i₀ (by omega) hπ hnil D hD hd,hold,hnew⟩

end Matrices
end NewProof.Mixed
