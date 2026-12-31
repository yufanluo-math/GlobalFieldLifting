module

public import NewProof.DiagonalTriples

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Proposition 7.4 on the literal joint range

The hypotheses on the local arithmetic are given in PrimeInput and
Kummer. The residue-field identification uses only the indicated
precision w+1. No upper bound is put on the determinant character
relative to the visible matrix precision.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded PowerSeries IsLocalRing
open scoped PowerSeries.WithPiTopology

variable {n G O E k : Type*} [Fintype n] [DecidableEq n] [Group G] [CommGroup E]
    [CommRing O] [IsLocalRing O] [Field k] [Finite k] [TopologicalSpace k]
    [DiscreteTopology k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    {I : Ideal O} [Module (ZMod p) (O ⧸ I)] {m w : ℕ}
    {P : G →* GL n (trunc I m)} {δ : G →* Oˣ} {ε : G →* E}
    {P₀ : G →* GL n (trunc I (3*w))} {ρ : G →* GL n (O ⧸ I)}
    {N : Set (Matrix n n (O ⧸ I))}

/-- All powers w chosen after the integral bounds are valid. In fact only
w ≥ 2 and the inequality on the exponents are needed. -/
theorem diagonal_detection (i₀ : n) {b c : ℕ} (hb : LevelBounds k i₀ b c w)
    (hw : 2 ≤ w) (hbc : b+c ≤ w-1) (hm : 3*w ≤ m)
    {π : O} (hi : I = Ideal.span {π}) (hπ : π ∈ maximalIdeal O)
    (s : trunc I (w+1) ≃+* Level k (w+1)) (hs : level k (w+1) X = s (proj I (w+1) π))
    (ζ : Oˣ) (hu : ζ.val = 1+π) {r : ℕ} (hz : ζ^(p^r) = 1) (ν : E →* (ZMod p)ˣ)
    (hρ : ∀ g, GeneralLinearGroup.map (res I (by omega)) (P g) = ρ g)
    (hd : ∀ g, GeneralLinearGroup.det (P g) = Units.map (proj I m).toMonoidHom (δ g))
    (hspan : ∀ Z : Matrix n n (O ⧸ I), Z.trace = 0 → Z ∈ Submodule.span (ZMod p) N)
    (hN : ∀ Z ∈ N, ∃ (τ : G) (A : Matrix n n O), (Ideal.Quotient.mk I).mapMatrix A = Z ∧
      δ τ = 1 ∧ ε τ = 1 ∧ AtMark (by omega) (by omega) P P₀ τ (π • A))
    (hdiag : ∀ i, ∃ τ, AtMark (by omega) (by omega) P P₀ τ (single i i π))
    (η : triples P δ ε → Dual n (Level k w) p)
    (hη : DualCrossed
      ((GeneralLinearGroup.map ((lower k w).comp (reduction (m := m) (by omega) s))).comp
        (matrixPart P δ ε)) (cycloPart P δ ε ν) η)
    (K A : n → Type*) [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, CommGroup (A i)]
    (ht : ∀ i, PrimeInput (K i) (A i) (matrixPart P δ ε) (extraPart P δ ε)
      (proj I m π) (Units.map (proj I m).toMonoidHom ζ) (ζ,1)
      ((lower k w).comp (reduction (m := m) (by omega) s)) (cycloPart P δ ε ν) η i) :
    DualKilled
      ((GeneralLinearGroup.map ((lower k w).comp (reduction (m := m) (by omega) s))).comp
        (matrixPart P δ ε)) (cycloPart P δ ε ν) η ((level k w X)^(w-1)) := by
  have hI : I ≤ maximalIdeal O := by rw [hi]; exact (Ideal.span_singleton_le_iff_mem _).mpr hπ
  let : IsLocalRing (trunc I m) := quotient_local hI (by omega)
  have hJ := triple_marked i₀ hi (by omega) (by omega) hρ hd hspan hN hdiag
  have hu' : (Units.map (proj I m).toMonoidHom ζ).val = 1 + proj I m π := by
    change proj I m ζ.val = _
    rw [hu,map_add,map_one]
  have hn : IsNilpotent (Ideal.span {proj I m π}) := by
    rw [← layer_uniformizer hi]
    exact layer_nilpotent I m
  have hz' : (ζ,(1:E))^(p^r) = 1 := by simp [hz]
  have hl : w+1 ≤ m := by omega
  exact diagonal_finite i₀ hb (by omega) hbc hJ hu' (quotient_mem hi) hn hz'
    (cyclo_trivial ν ζ) _ (reduction_surjective hl s) (reduction_kernel hi hl s) hs hη
    fun i => (ht i).atPrime hη

#print axioms diagonal_detection
end NewProof.Diagonal
