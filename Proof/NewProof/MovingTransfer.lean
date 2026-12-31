module

public import NewProof.MovingStart
public import NewProof.MovingTwist

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The one old prime in Lemma 5.2. We remove only the ramification
added to the working set for the sake of the external quotient. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [DecidableEq P] {S : Finset P} [Fintype I]
local notation "A" => ZMod p
local notation "U" => Row Γ A

variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {ρ : Γ →* (M ≃ₗ[ZMod p] M)}


omit [TopologicalSpace G] in
theorem base_unit (q : B) : base X S (fun _ : Unit => q) = insert (X.prime q) S := by
  ext a
  simp [mem_base,or_comm,eq_comm]

omit [TopologicalSpace G] in
theorem add_prime_union (q : P) (W : Finset P) :
    insert q S ∪ W = S ∪ insert q W := by
  ext
  simp only [mem_union,mem_insert]
  tauto

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [NeZero p]

theorem transfer_cocycle (hp : 2 ≤ p) (th : ArithmeticAt X σ χ p S)
    {F : G →* E} (hF : IsLocallyConstant (F : G → E)) (fin : ∃ W, X.Supported W F)
    (q : B) (hq : X.prime q ∉ S) (sq : X.Split σ.ker q) (Δ : G) (hΔ : Δ ∈ ⁅σ.ker,σ.ker⁆)
    (ρ : Γ →* (M ≃ₗ[A] M)) (v : M) (avoid : Finset P) :
    ∃ (f : ZMod (p+1) → B) (z : G → M), X.Distinct f ∧
      X.Avoids f (insert (X.prime q) S ∪ avoid) ∧
      Cocycle σ ρ z ∧ (∀ r, X.prime r ∈ S → CoboundaryAt X σ ρ z r) ∧
      Unram X (insert (X.prime q) S ∪ univ.image (X.prime ∘ f)) z ∧
      z (X.τ q) = -v ∧ z (X.φ q) = 0 ∧
      ∀ i, X.Split σ.ker (f i) ∧ (∀ t ∈ X.inertia (f i), F t = 1) ∧
        F (X.φ (f i)) = F (X.φ q*Δ) ∧ z (X.τ (f i)) = v ∧ z (X.φ (f i)) = 0 := by
  obtain ⟨W,hW⟩ := fin
  let T := S ∪ W.erase (X.prime q)
  have inc : S ⊆ T := subset_union_left
  have nq : X.prime q ∉ T := by simp [T,hq]
  have fs : X.Supported (insert (X.prime q) T) F := by
    intro r hr
    apply hW
    intro h
    by_cases eq : X.prime r = X.prime q
    · exact hr (mem_insert.mpr (.inl eq))
    · exact hr (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨eq,h⟩)))
  obtain ⟨ar⟩ := th.ar T inc
  obtain ⟨orig⟩ := th.ar S (Subset.refl _)
  have init : Origin X σ p p T F (fun _ : Unit => q) (X.φ q) Δ :=
    { apart := fun _ _ _ => Subsingleton.elim _ _
      outside := fun _ => nq
      split := fun _ => sq
      first := fun _ => rfl
      finite := by rw [base_unit]; exact fs
      cont := hF
      ker := sq (X.φmem _)
      eval := fun _ _ _ _ => by simp
      comm := hΔ }
  obtain ⟨f,z,dist,ha,hz,hl,hu,ho,hn⟩ :=
    module_moving hp ar (th.ram.mono inc) init 1 (pow_one _).symm ρ v avoid
  rw [base_unit] at ha hu
  refine ⟨f,z,dist,?_,hz,fun r h => hl r (inc h),?_,(ho ()).1,(ho ()).2,?_⟩
  · intro i h
    apply ha i
    exact (mem_union.mp h).elim (fun e => mem_union_left _ (insert_subset_insert _ inc e))
      (mem_union_right _)
  · rw [add_prime_union]
    unfold base at hu
    rw [add_prime_union] at hu
    exact drop_support orig.support hl hu
  · intro i
    exact ⟨(hn i).1,fs _ (fun h => ha i (mem_union_left _ h)),(hn i).2⟩

#print axioms transfer_cocycle
end NewProof.Moving
end
