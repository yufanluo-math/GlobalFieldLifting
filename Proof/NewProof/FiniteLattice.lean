module

public import NewProof.LocalRealFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The full local lattice at a finite group

Averaging a cocycle only gives a coboundary after multiplication
by the group order. Saturation removes this factor even when the
order is divisible by the residue characteristic.
-/
noncomputable section
namespace NewProof.Local.Lattice
open Matrix IsDiscreteValuationRing
set_option maxRecDepth 6600
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 86000
variable {G ι R : Type} [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  {π : R} {σ : G →* GL ι R} {t t' : ℕ} (A : Lattice π t σ)

theorem cancel_powers (z : Cochain G ι R) (r : ℕ) (h : π^r • z ∈ A.Z) : z ∈ A.Z := by
  induction r with
  | zero => simpa only [pow_zero,one_smul] using h
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    exact ih (A.saturated _ h)

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem cancel_nonzero (hπ : Irreducible π) (z : Cochain G ι R)
    {r : R} (hr : r ≠ 0) (h : r • z ∈ A.Z) : z ∈ A.Z := by
  obtain ⟨i,u,hu⟩ := eq_unit_mul_pow_irreducible hr hπ
  have hh := A.Z.smul_mem (↑u⁻¹ : R) h
  rw [← mul_smul,hu,← mul_assoc,Units.inv_mul,one_mul] at hh
  exact A.cancel_powers z i hh

variable [Finite G] [CharZero R]

theorem of_cocycle (hπ : Irreducible π) {z : Cochain G ι R}
    (hz : ∀ g h, z (g*h) = z g + (σ g).val * z h * (σ g)⁻¹.val) : z ∈ A.Z := by
  let := Fintype.ofFinite G
  let B := ∑ g, z g
  have he : (Fintype.card G : R) • z = matrixCobound σ B := by
    funext g
    have h : B = (Fintype.card G : R) • z g + (σ g).val * B * (σ g)⁻¹.val := by
      calc
        B = ∑ h, z (g*h) := (Equiv.sum_comp (Equiv.mulLeft g) z).symm
        _ = _ := by
          simp only [hz, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, B,
            Finset.mul_sum, Finset.sum_mul, Nat.cast_smul_eq_nsmul]
    exact (eq_sub_iff_add_eq.mpr h.symm)
  have hn : (Fintype.card G : R) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact A.cancel_nonzero hπ _ hn (he.symm ▸ A.cobound B)

theorem canonical (hπ : Irreducible π) (B : Lattice π t' σ) :
    A.Z = B.Z ∧ t = t' := by
  have eq : A.Z = B.Z := le_antisymm
    (fun z hz => B.of_cocycle hπ (A.cocycle z hz))
    (fun z hz => A.of_cocycle hπ (B.cocycle z hz))
  refine ⟨eq,?_⟩
  rw [← A.rank,← B.rank,eq]

#print axioms canonical
end NewProof.Local.Lattice
end
